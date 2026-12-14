# AGDA SETTINGS

# agda binary
AGDA             := agda
# directory containing agda main module
ROOT             := ../..
# name of agda main module
AGDA_MAIN_MODULE := Inception
# directory for agda-generated latex files
AGDA_LATEX_DIR   := agda-latex
# helper script to extract latex code between tags and transform unicode
AGDA_TAGS        := agda-tags.awk
# arguments to agda binary for latex generation
AGDA_ARGS        ?= --only-scope-checking
# setting this to 1 regenerates agda latex code when lagda files change
AGDA_GENERATE    ?= 0
# all lagda files
LAGDA            := $(patsubst $(ROOT)/%,%,\
                    $(shell find $(ROOT)/$(AGDA_MAIN_MODULE) -name '*.lagda' \
                       | LC_ALL=C sort))
# intermediate agda-generated latex files (code snippets between tags will be
# extracted from them)
AGDA_LATEX_FILES := $(patsubst %.lagda,%.tex,$(addprefix $(AGDA_LATEX_DIR)/,$(LAGDA)))

# HELPER FUNCTIONS

# get tags from a file
tags_of           = $(shell [ -f "$(1)" ] && sed -n 's/^%<\*\([^>]*\)>.*/\1/p' "$(1)")
# (lagda source file : tag) pairs
PAIRS            := $(foreach f,$(LAGDA),$(addprefix $(f):,$(call tags_of,$(ROOT)/$(f))))
# first projection getting lagda source
toksrc            = $(word 1,$(subst :, ,$(1)))
# second projection getting tag
toktag            = $(word 2,$(subst :, ,$(1)))
# snippet file of format PATH/TO/MODULE-TAG.tex
SNIPFILE          = $(AGDA_LATEX_DIR)/$(patsubst %.lagda,%-$(call toktag,$(1)).tex,$(call toksrc,$(1)))
# intermediate latex file PATH/TO/MODULE.tex
MIDFILE           = $(AGDA_LATEX_DIR)/$(patsubst %.lagda,%.tex,$(call toksrc,$(1)))

# all snippet files
SNIPS            := $(foreach p,$(PAIRS),$(call SNIPFILE,$(p)))

################################################################################

# all sources needed to build the paper
SOURCES = $(wildcard *.tex *.cls *.sty *.bib)
# sources for the arxiv version
ARXIV_SOURCES = $(filter-out $(wildcard *lics*),$(wildcard *.tex *.cls *.sty *.bib *.bbl) cc-by.pdf lipics-logo-bw.pdf)
# sources for the camera-ready version
TYPESPP_SOURCES = lics27-inc.tex $(filter-out $(wildcard *arxiv*)$(wildcard *lics*),$(wildcard *.tex *.cls *.sty *.bib *.bbl))
# targets to build: full paper, and the stripped submission
TARGETS = lics27-inc.pdf arxiv-inc.pdf
# latexmk setup
DEPS_DIR = .deps
ENGINE = -pdf
LATEXMKFLAGS ?=
LATEXMK = latexmk -recorder -use-make $(ENGINE) $(LATEXMKFLAGS)
# output dir for ci drafts
DISTDIR ?= dist

all: $(TARGETS)

lics27-inc.pdf: $(SOURCES) $(SNIPS)
	$(LATEXMK) lics27-inc.tex

arxiv-inc.pdf: $(SOURCES)
	$(LATEXMK) arxiv-inc.tex

cont: continuous
continuous: LATEXMK += -f -interaction=nonstopmode -pvc
continuous: $(SOURCES)
	$(LATEXMK) arxiv-inc.tex

arxiv.tar.gz:
	tar achvf arxiv.tar.gz $(ARXIV_SOURCES)

lics27-inc.zip: $(SOURCES)
	zip lics27-inc.zip $(TYPESPP_SOURCES)

# check body page count using the body-end label
PAGELIMIT = 22
check-pages: lics27-inc.pdf
	@n=$$(sed -n 's/^\\newlabel{body-end}{{[^}]*}{\([^}]*\)}.*/\1/p' lics27-inc.aux | sed 's/.*://'); \
	test -n "$$n" || { echo "error: no body-end label" >&2; exit 1; }; \
	echo "lics27-inc: body $$n/$(PAGELIMIT) pages (+refs)"; \
	if [ -n "$$GITHUB_STEP_SUMMARY" ]; then echo "lics27-inc: body $$n/$(PAGELIMIT) pages (+refs)" >> "$$GITHUB_STEP_SUMMARY"; fi; \
	if [ "$$n" -gt "$(PAGELIMIT)" ]; then \
	  msg="lics27-inc: body is $$n pages, over the limit of $(PAGELIMIT)"; \
	  if [ -n "$$GITHUB_ACTIONS" ]; then echo "::warning::$$msg"; else echo "warning: $$msg" >&2; fi; \
	fi

dist: all check-pages
	rm -rf $(DISTDIR) && mkdir -p $(DISTDIR)
	cp $(TARGETS) $(DISTDIR)/

clean:
	latexmk -c
	rm -rf $(DISTDIR)

distclean: clean
	latexmk -C

cache-clean:
	rm -rf `biber --cache`

################################################################################

ifeq ($(AGDA_GENERATE),1)

define AGDA_RULE
$(AGDA_LATEX_DIR)/$(1:.lagda=.tex): $(ROOT)/$(1)
	@mkdir -p $$(@D)
	$(AGDA) -i $(ROOT) --latex --latex-dir=$(AGDA_LATEX_DIR)/ $(AGDA_ARGS) $(ROOT)/$(1)
endef
$(foreach f,$(LAGDA),$(eval $(call AGDA_RULE,$(f))))

define SNIP_RULE
$(call SNIPFILE,$(1)): $(call MIDFILE,$(1)) $(AGDA_TAGS)
	@mkdir -p $$(@D)
	awk -v TAG=$(call toktag,$(1)) -f $(AGDA_TAGS) $$< > $$@
endef
$(foreach p,$(PAIRS),$(eval $(call SNIP_RULE,$(p))))

agda: agda-snippets

agda-snippets: $(SNIPS)
	@rm -f $(AGDA_LATEX_FILES)
	@rm -f $(AGDA_LATEX_DIR)/agda.sty

agda-latex: $(AGDA_LATEX_FILES)

.INTERMEDIATE: $(AGDA_LATEX_FILES)

else

agda agda-latex agda-snippets:
	@$(MAKE) --no-print-directory AGDA_GENERATE=1 $@

endif

agda-clean:
	rm -rf $(AGDA_LATEX_DIR)

.PHONY: dist check-pages clean distclean cache-clean cont continuous agda agda-latex agda-snippets agda-clean all
