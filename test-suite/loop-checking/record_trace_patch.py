# Temporarily instrument the extracted uGraph0.ml to record the universe
# workload: each pushed universe context and each checked constraint.
import sys
p = sys.argv[1]
s = open(p).read()
helpers = '''
let __trace_out = lazy (match Sys.getenv_opt "METAROCQ_UNIV_TRACE" with
  | Some f -> Some (open_out f) | None -> None)
let __trace s = match Lazy.force __trace_out with
  | Some oc -> output_string oc s; output_char oc '\\n'
  | None -> ()
let () = at_exit (fun () -> match Lazy.force __trace_out with
  | Some oc -> close_out oc | None -> ())
let __bs = Caml_bytestring.caml_string_of_bytestring
'''
lines = s.split('\n')
# insert helpers after the last 'open' line
last_open = max(i for i, l in enumerate(lines) if l.startswith('open '))
lines.insert(last_open + 1, helpers)
s = '\n'.join(lines)
old_push = 'let push_uctx g uctx ='
assert s.count(old_push) == 1
s = s.replace(old_push,
  'let rec push_uctx g uctx =\n'
  '  __trace ("P " ^ __bs (print_lset (fst uctx)) ^ " | " ^\n'
  '    __bs (print_univ_constraint_set (snd uctx)));\n'
  '  push_uctx_body g uctx\nand push_uctx_body g uctx =', 1)
old_check = 'let checkb =\n  UnivLoopChecking.UnivLoopChecking.check\n'
assert s.count(old_check) == 1
s = s.replace(old_check,
  'let checkb m c =\n'
  '  let r = UnivLoopChecking.UnivLoopChecking.check m c in\n'
  '  __trace ("C " ^ __bs (print_univ_constraint c) ^\n'
  '    (if r then " : true" else " : false")); r\n', 1)
open(p, 'w').write(s)
print("patched", p)
