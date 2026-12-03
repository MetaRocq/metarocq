(** The plugin with binary integers extracted to OCaml integers (see
    ExtractionInt.v). It defines the same commands as [Loader]: load only
    one of them. *)
From MetaRocq.Template Require ExtractableLoader.
Declare ML Module "rocq-metarocq-loop-checking-int.plugin".
