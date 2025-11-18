ECHO = /usr/bin/env echo

PROOFS = $(wildcard *.sp)  
RUNLOGDIR=_build/squirrel_log

%.ok: %.sp
	@mkdir -p `dirname $(RUNLOGDIR)/$(@:.ok=.sp)`
	@if squirrel $(@:.ok=.sp) \
	  > $(RUNLOGDIR)/$(@:.ok=.sp) \
	  2> $(RUNLOGDIR)/$(@:.ok=.sp.stderr) \
	 ; then $(ECHO) "[ OK ] $(@:.ok=.sp)" ; \
	 else $(ECHO) "[FAIL] $(@:.ok=.sp)" >> squirrel_log.ko ; $(ECHO) "[FAIL] $(@:.ok=.sp)" ; fi

example: 
	@rm -rf `$(RUNLOGDIR)/examples` squirrel_log.ko
	@$(ECHO) "================== EXAMPLES ======================"
	@$(ECHO) "Running proofs, all *.sp files."
	@$(ECHO) "In case of failures, check that Squirrel"
	@$(ECHO) "is at commit 1ae7a84a36c199a107f4e66e97b180cf2d287656"
	@$(MAKE) -j4 examples_end

# Run PROVER_EXAMPLES as a dependency, then check for errors.
examples_end: $(PROOFS:.sp=.ok)
	@$(ECHO)
	@if test -f squirrel_log.ko ; then \
	  wc -l < squirrel_log.ko | tr -d '\n'; $(ECHO) " tests failed:" ; \
	  cat squirrel_log.ko | sort ; rm -f squirrel_log.ko ; exit 1 ; \
	 else $(ECHO) All examples passed successfully. ; fi

default: example
