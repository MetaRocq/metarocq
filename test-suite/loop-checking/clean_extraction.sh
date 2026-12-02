#!/usr/bin/env bash

# Lowercase the extracted modules of the two variants of the plugin, then
# remove those already linked in the template_rocq plugin, as in
# erasure-plugin/clean_extraction.sh.
#
# - gen-src (theories/Extraction.v): binary integers, as in the template
#   plugin, whose extracted modules are all shared.
# - gen-src-int (theories/ExtractionInt.v): binary integers extracted to
#   OCaml integers (MR_ExtrOCamlZPosInt). This variant keeps its own copies
#   of the template plugin's modules whose extraction depends on the
#   representation of integers (those differing from gen-src), and of the
#   template modules depending on them, except the modules shared with the
#   template plugin ($shared below).
#   The list of its files and its .mlpack are written here.

set -e

(cd gen-src && ./to-lower.sh > /dev/null)
(cd gen-src-int && ./to-lower.sh > /dev/null)

files=`grep "^[^#].*mli\?$" ../../template-rocq/_PluginProject.in`
mods=`for f in $files; do b=${f##*/}; echo ${b%.*}; done | sort -u`
# The modules whose types the plugin exchanges with the template plugin
# (its commands are run by the template plugin's interpreter of the
# extractable monad, on the universes and terms it builds): never copied.
shared="universes0 levels sorts0 ast0 basicAst environment extractable
  kernames bytestring string0"

# After a new extraction, drop the copies renamed by the previous run.
for m in $mods; do
  if [ -f gen-src-int/$m.ml ]; then rm -f gen-src-int/*_int.ml*; break; fi
done

# The template modules whose extraction differs with OCaml integers.
differ=""
for m in $mods; do
  for e in ml mli; do
    if [ -f gen-src-int/$m.$e ] && ! cmp -s gen-src/$m.$e gen-src-int/$m.$e
    then differ="$differ $m"; break
    fi
  done
done

# With the template modules depending on them, except the shared ones.
keep=`ocamldep -modules gen-src-int/*.ml | awk \
  -v differ="$differ" -v mods="$(echo $mods)" -v shared="$(echo $shared)" '
  BEGIN {
    n = split(shared, s, " "); for (i = 1; i <= n; i++) sh[s[i]] = 1
    n = split(differ, a, " ")
    for (i = 1; i <= n; i++) if (!(a[i] in sh)) keep[a[i]] = 1
    n = split(mods, b, " "); for (i = 1; i <= n; i++) tmpl[b[i]] = 1
  }
  {
    f = $1; sub(/:$/, "", f); sub(/.*\//, "", f); sub(/\.ml$/, "", f)
    for (i = 2; i <= NF; i++)
      dep[f] = dep[f] " " tolower(substr($i, 1, 1)) substr($i, 2)
  }
  END {
    do {
      changed = 0
      for (t in tmpl)
        if (!(t in keep) && !(t in sh) && (t in dep)) {
          n = split(dep[t], d, " ")
          for (i = 1; i <= n; i++)
            if (d[i] in keep) { keep[t] = 1; changed = 1; break }
        }
    } while (changed)
    for (k in keep) print k
  }' | sort`

echo "Removing from gen-src:" $files
rm -f $files
echo "Keeping in gen-src-int:" $keep
for m in $mods; do
  case " `echo $keep` " in
    *" $m "*) ;;
    *) rm -f gen-src-int/$m.ml gen-src-int/$m.mli ;;
  esac
done

# No interfaces: their signatures spell the shared modules of the template
# plugin and the copies alike (e.g. [Int0.Z_as_Int.t], the type of the
# heights of the shared [Levels.LevelSet] and of the plugin's own sets),
# which the renaming below cannot tell apart. OCaml infers them.
rm -f gen-src-int/*.mli

# The plugin opens the template plugin's modules (-open), which shadow its
# own modules of the same name: the kept copies are renamed M -> M_int,
# with the references to them.
# Exception: the positives of univLevelSets and univLoopChecking are those
# of the shared [Levels.valuation] (converted from and to [nat]), so
# [BinPos] remains the template plugin's there. OCaml checks the choice.
valuation_files="gen-src-int/univLevelSets.ml gen-src-int/univLoopChecking.ml"
for m in $keep; do
  M="`echo ${m:0:1} | tr '[:lower:]' '[:upper:]'`${m:1}"
  [ -f gen-src-int/$m.ml ] && mv gen-src-int/$m.ml gen-src-int/${m}_int.ml
  targets=`ls gen-src-int/*.ml`
  if [ $m = binPos ]; then
    for f in $valuation_files; do targets=`echo "$targets" | grep -v "^$f$"`; done
  fi
  perl -pi -e "s/\\b$M\\./${M}_int./g; s/^open $M\$/open ${M}_int/" $targets
done

# The files of the plugin with OCaml integers, and its modules in
# dependency order.
ls gen-src-int/*.ml > gen-src-int/plugin-files
{ for f in `ocamldep -sort gen-src-int/*.ml`; do
    b=${f##*/}; b=${b%.ml}
    echo "`echo ${b:0:1} | tr '[:lower:]' '[:upper:]'`${b:1}"
  done
  echo G_metarocq_loop_checking_int_plugin
} > src-int/metarocq_loop_checking_int_plugin.mlpack
