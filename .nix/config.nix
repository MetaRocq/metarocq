## The CertiRocq that CI builds for a MetaRocq PR: when the first line of
## the PR's description links to a CertiRocq PR, as in
##   Needs https://github.com/CertiRocq/certirocq/pull/270
## the head commit of that PR ("#270"), otherwise (pushes to 9.1, local
## nix-shell) CertiRocq's main branch.  The workflow passes the description
## in PR_BODY, and an edit of the description reruns CI.  CertiRocq does the
## same for MetaRocq, with a "MetaRocq: #<PR>" line in its PRs' descriptions.
## Likewise the vo-checker (MetaRocq/vo-checker, the theories of the .vo reader
## that CertiRocq compiles): a "VoChecker: <version>" line of the description,
## e.g. "VoChecker: #3", or its main branch.
let
  prBody = builtins.getEnv "PR_BODY";
  prLines = builtins.filter
    (line: builtins.isString line && builtins.match "[[:space:]]*" line == null)
    (builtins.split "\r?\n" prBody);
  firstLine = if prLines == [ ] then "" else builtins.head prLines;
  certirocqPR = builtins.match
    (".*https?://(www\\.)?github\\.com/[Cc]erti[Rr]ocq/[Cc]erti[Rr]ocq"
     + "/pull/([0-9]+)([^0-9].*)?") firstLine;
  certirocqVersion =
    if certirocqPR == null then "main"
    else "#" + builtins.elemAt certirocqPR 1;
  vocheckerVersions = builtins.concatMap (line:
    let m = builtins.match
      "[[:space:]]*[Vv]o-?[Cc]hecker:[[:space:]]*([^[:space:]]+)[[:space:]]*" line;
    in if m == null then [ ] else m) prLines;
  vocheckerVersion =
    if vocheckerVersions == [ ] then "main" else builtins.head vocheckerVersions;
in
{
  ## DO NOT CHANGE THIS
  format = "1.0.0";
  ## unless you made an automated or manual update
  ## to another supported format.

  ## The attribute to build from the local sources,
  ## either using nixpkgs data or the overlays located in `.nix/coq-overlays`
  ## Will determine the default main-job of the bundles defined below
  attribute = "metarocq";

  no-rocq-yet = true;

  ## The attribute whose environment `nix-shell` (and `nix-build` without
  ## `--argstr job`) gives: metarocq-utils, the MetaRocq package depending
  ## on no other one, so that the shell has the dependencies of MetaRocq
  ## (Stdlib, Equations, ExtLib) and none of the MetaRocq packages, which
  ## are built in the shell with dune (metarocq's shell would build them all
  ## with Nix first).  See shell.nix, which nix-shell uses.
  shell-attribute = "metarocq-utils";

  ## Maybe the shortname of the library is different from
  ## the name of the nixpkgs attribute, if so, set it here:
  # pname = "{{shortname}}";

  ## Lists the dependencies, phrased in terms of nix attributes.
  ## No need to list Coq, it is already included.
  ## These dependencies will systematically be added to the currently
  ## known dependencies, if any more than Coq.
  ## /!\ Remove this field as soon as the package is available on nixpkgs.
  ## /!\ Manual overlays in `.nix/coq-overlays` should be preferred then.
  # buildInputs = [ ];
  buildInputs = [ "equations" "ExtLib" ];
  nativeBuildInputs = [ "equations" ];

  ## Indicate the relative location of your _CoqProject
  ## If not specified, it defaults to "_CoqProject"
  # coqproject = "_CoqProject";

  ## select an entry to build in the following `bundles` set
  ## defaults to "default"
  default-bundle = "rocq-9.1";

  # MetaRocq is expected to be compatible with a single coq version
  bundles."rocq-9.1" = {
    rocqPackages.rocq-core.override.version = "9.1";
    coqPackages.equations.override.version = "1.3.1+9.1";
    coqPackages.equations.job = false;
    coqPackages.ExtLib.override.version = "0.13.0";
    coqPackages.ExtLib.job = false;
    coqPackages.coq.override.version = "9.1";
    coqPackages.stdlib.override.version = "9.0.0";
    coqPackages.stdlib.job = false;

    ## CertiRocq, the main client of the erasure pipeline, built with dune
    ## from its main branch, which follows Rocq 9.1 and MetaRocq 9.1, with
    ## the jobs of CertiRocq's own CI: its theories (CertiRocq-theories, into
    ## dune's cache, which the other two start from), its packages and their
    ## tests, with the plugin on CompCert's backend (CertiRocq), and the
    ## bootstrapped compiler and checker and the .vo reader (CertiRocq-bootstrap).
    ## The overlays in .nix/coq-overlays/CertiRocq* are copies of those of
    ## CertiRocq's main branch: the job certirocq-overlays checks that they
    ## are those of the CertiRocq version built.  A PR that needs a matching
    ## CertiRocq change links to the CertiRocq PR on the first line of its
    ## description (see certirocqVersion above): no pin to commit, nor to
    ## revert before merging.
    ## CompCert and WasmCert do not depend on MetaRocq: their own jobs build
    ## (and cache) them in parallel with MetaRocq's.  Their other dependencies
    ## are built inside these jobs.
    coqPackages.CertiRocq.override.version = certirocqVersion;
    coqPackages.CertiRocq-theories.job = true;
    coqPackages.CertiRocq-bootstrap.job = true;
    ## The theories of the .vo reader, which CertiRocq's bootstrap compiles:
    ## vo-checker, built on this MetaRocq, by its overlay in
    ## .nix/coq-overlays/metarocq-vo-checker (a copy of vo-checker's, as CertiRocq's).
    coqPackages.metarocq-vo-checker.override.version = vocheckerVersion;
    coqPackages.metarocq-vo-checker.job = true;
    coqPackages.compcert.override.version = "3.17";
    coqPackages.wasmcert.override.version = "v2.2.2";

    ## One job per MetaRocq package, as on main: each is built once, in
    ## parallel when possible, and CertiRocq waits for the ones it uses.
    coqPackages.metarocq-utils.job = true;
    coqPackages.metarocq-common.job = true;
    coqPackages.metarocq-template.job = true;
    coqPackages.metarocq-pcuic.job = true;
    coqPackages.metarocq-safechecker.job = true;
    coqPackages.metarocq-template-pcuic.job = true;
    coqPackages.metarocq-erasure.job = true;
    coqPackages.metarocq-translations.job = true;

    push-branches = ["9.1"];
    ## genNixActions does not know that the CertiRocq and CertiRocq-bootstrap
    ## jobs start from the cache of CertiRocq-theories (an optional argument of
    ## the overlay): after regenerating the workflow, add CertiRocq-theories
    ## back to their needs and to their previous CI targets, and the job
    ## certirocq-overlays (.nix/check-certirocq-overlays.sh).  The vo-checker
    ## job, and the dependencies of those two jobs on it, were added by hand
    ## as well.
    ## genNixActions makes the workflow run on pull_request_target, and on
    ## pull_request only for changes to the workflow file.  After regenerating
    ## .github/workflows/nix-action-rocq-9.1.yml, replace its pull_request and
    ## pull_request_target triggers by a plain, unfiltered pull_request one,
    ## as on main, so that each PR runs the workflow of its base branch (fork
    ## PRs then cannot push to the metacoq cache, but are still built), with
    ## the "edited" type, and add back its top-level env PR_BODY (the PR's
    ## description, which chooses the CertiRocq version: see
    ## certirocqVersion above).
    ## Until coq-nix-toolbox has it, also edit by hand the step "Determine
    ## which commit to test" of each job: its trial merge with the base gets a
    ## git identity (the runners have none, and git merge needs one even with
    ## --no-commit: without it, the step tested the head of the PR instead of
    ## its merge), and it warns when it tests the head.
  };

  ## Cachix caches to use in CI
  ## Below we list some standard ones
  cachix.coq = {};
  cachix.coq-community = {};

  ## If you have write access to one of these caches you can
  ## provide the auth token or signing key through a secret
  ## variable on GitHub. Then, you should give the variable
  ## name here. For instance, coq-community projects can use
  ## the following line instead of the one above:
  cachix.metacoq.authToken = "CACHIX_AUTH_TOKEN";

  ## Or if you have a signing key for a given Cachix cache:
  # cachix.my-cache.signingKey = "CACHIX_SIGNING_KEY"

  ## Note that here, CACHIX_AUTH_TOKEN and CACHIX_SIGNING_KEY
  ## are the names of secret variables. They are set in
  ## GitHub's web interface.
}
