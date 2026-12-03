(** The plugin with binary integers extracted to OCaml integers (see
    ../src-int/dune). It defines the same commands as [Loader]: load only
    one of them. *)
From MetaRocq.Template Require ExtractableLoader.
Declare ML Module "rocq-metarocq-test-suite.loop-checking-int".
