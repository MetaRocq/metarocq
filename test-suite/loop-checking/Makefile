all: coq plugin plugin-int

coq: Makefile.rocq
	$(MAKE) -f Makefile.rocq
	./clean_extraction.sh

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

Makefile.plugin: _PluginProject
	rocq makefile -f _PluginProject -o Makefile.plugin

_RocqProject: _RocqProject.in metarocq-config
	cat metarocq-config > _RocqProject
	cat _RocqProject.in >> _RocqProject

_PluginProject: _PluginProject.in metarocq-config
	cat metarocq-config > _PluginProject
	cat _PluginProject.in >> _PluginProject

plugin: Makefile.plugin coq
	$(MAKE) -f Makefile.plugin

# The plugin with OCaml integers: its extracted files are only known after
# extraction (see clean_extraction.sh).
_PluginProjectInt: _PluginProjectInt.in metarocq-config gen-src-int/plugin-files
	cat metarocq-config > _PluginProjectInt
	cat _PluginProjectInt.in gen-src-int/plugin-files >> _PluginProjectInt

Makefile.plugin-int: _PluginProjectInt
	rocq makefile -f _PluginProjectInt -o Makefile.plugin-int

plugin-int: coq
	$(MAKE) Makefile.plugin-int
	$(MAKE) -f Makefile.plugin-int

.PHONY: plugin plugin-int

clean: Makefile.rocq Makefile.plugin
	$(MAKE) -f Makefile.rocq clean
	$(MAKE) -f Makefile.plugin clean
	if [ -f Makefile.plugin-int ]; then $(MAKE) -f Makefile.plugin-int clean; fi

.merlin:
	make -f Makefile.plugin .merlin

cleanplugin: Makefile.plugin
	make -f Makefile.plugin clean
