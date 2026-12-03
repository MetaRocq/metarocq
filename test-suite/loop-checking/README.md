# Plugin to run universe checking using Bezem & Coquand's loop-checking algorithm

This is directly based on the plugin-demo, see that plugin for documentation on how to use 
the extractable template monad.

# Universe checking

The plugin adds a new command:

`MetaCoq Check Universes`

This can be used at any point in a file to launch a check that the universe constraints declared
at this point do not imply a loop and hence have a model in natural numbers. The model is printed 
as output (along with timing information if `MetaCoq Set Timing` is set).

The `theories/test.v` file performs this check on all files in the Coq Standard Library.

# Two variants

The plugin is built twice, from two extractions of the same code:

- `rocq-metarocq-test-suite.loop-checking` (`src`, extracted by
  `src/ExtractLoopChecking.v`, loaded by `theories/Loader.v`): binary
  integers (`positive`, `N`, `Z`), as in the template plugin, whose extracted
  modules it shares.
- `rocq-metarocq-test-suite.loop-checking-int` (`src-int`, extracted by
  `src-int/gen-src-int/ExtractLoopCheckingInt.v`, loaded by
  `theories/LoaderInt.v`): binary integers extracted to OCaml's `int`
  (`theories/MR_ExtrOCamlZPosInt.v`). It has its own copies of the modules
  whose extraction depends on the representation of integers, and shares the
  others, including the universes and terms exchanged with the template
  plugin. As these copies are only known after extraction,
  `src-int/bundle.sh` computes them, comparing the two extractions, and
  bundles the plugin's extracted modules in one OCaml module.

Both define the same commands: load only one of them. `test/test_int.v` and
`test/color_workload_int.v` are the tests below with the second variant.

# Replaying a recorded workload

`MetaRocq Replay Color Workload` (see `test/color_workload.v`) replays the
universe workload of `MetaRocq UnsafeCheck color.main` (`test-suite/color.v`):
it enforces the global universe context, pushes the local contexts of
polymorphic definitions on top of it, and runs the universe checks made during
type checking, comparing the answers with the recorded ones. With `Set MetaRocq
Timing`, it prints the time spent enforcing, pushing and checking.

The workload in `theories/ColorWorkload.v` is generated, do not edit it. To
record it again:

1. Instrument the extracted universe graph of the safechecker plugin: copy
   the extracted `_build/default/src/safechecker-plugin/uGraph0.ml` to
   `../../src/safechecker-plugin/`, remove `uGraph0` from the
   `extracted_modules` of `../../src/safechecker-plugin/dune` (so that dune
   uses the copy), patch the copy, and run the check with
   `METAROCQ_UNIV_TRACE` set:

       python3 record_trace_patch.py ../../src/safechecker-plugin/uGraph0.ml
       METAROCQ_UNIV_TRACE=trace.txt dune build <the file running the check>

   where the file runs `MetaRocq UnsafeCheck color.main`.
2. Generate the workload: `python3 record_workload.py trace.txt
   theories/ColorWorkload.v color`.
3. Remove the copy of `uGraph0.ml` and restore `uGraph0` in the dune file.
