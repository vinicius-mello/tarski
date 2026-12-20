# Livro: gera as caixas "No Tarski" e compila com LuaLaTeX.
#   make                      livro completo
#   make URL=https://…/       links e QR para outro endereço do app
TARSKI_APP ?= ..
URL ?= https://vinicius-mello.github.io/tarski/
export TEXINPUTS := .:$(TARSKI_APP)/latex//:

livro.pdf: FORCE
	node $(TARSKI_APP)/bin/tarski-latex.js livro.tex $(if $(URL),--url $(URL))
	latexmk -lualatex -interaction=nonstopmode -halt-on-error livro.tex

limpar:
	latexmk -c livro.tex
	rm -rf tarski-gerado

.PHONY: FORCE limpar
