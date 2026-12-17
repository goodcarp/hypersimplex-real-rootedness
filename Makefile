# Shortcuts for verify.sh. Plain `make` runs the quick check.
.PHONY: quick signs certificates arb lean all
quick signs certificates arb lean all:
	./verify.sh $@
