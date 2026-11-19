.PHONY: verify verify-python verify-cached verify-lean verify-navigator generate-certs paper audit-paper

VERIFY_FLAGS ?= $(if $(USE_CACHED),--use-cached,)

verify: verify-python verify-lean verify-navigator

verify-python:
	python3 referee_kit/verify_standalone.py $(VERIFY_FLAGS)

verify-cached:
	python3 referee_kit/verify_standalone.py --use-cached

generate-certs:
	python3 referee_kit/generate_from_first_principles.py --emit-shards

verify-lean:
	zsh referee_kit/run_kernel_audit.sh

verify-navigator:
	cd docs/navigator && node check-paths.cjs && node planning.test.cjs

paper:
	cd Papers/four_colour_formal_2026 && python3 build_paper_assets.py && pdflatex -interaction=nonstopmode four_colour_formal_2026.tex && bibtex four_colour_formal_2026 && pdflatex -interaction=nonstopmode four_colour_formal_2026.tex && pdflatex -interaction=nonstopmode four_colour_formal_2026.tex

audit-paper:
	cd Papers/lean_four_colour_audit_2026 && pdflatex -interaction=nonstopmode lean_four_colour_deductive_audit.tex && pdflatex -interaction=nonstopmode lean_four_colour_deductive_audit.tex
