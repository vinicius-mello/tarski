#!/usr/bin/env python3
"""Servidor de desenvolvimento: como `python3 -m http.server`, mas sem cache.

Os módulos ES (src/, web/) mudam a cada edição; sem `Cache-Control: no-cache`,
o navegador pode continuar usando uma versão antiga deles.
Uso: python3 bin/serve.py [porta]   (padrão 8000, só em 127.0.0.1)
"""
import functools, http.server, os, sys

class NoCache(http.server.SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header('Cache-Control', 'no-cache')
        super().end_headers()

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
port = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
handler = functools.partial(NoCache, directory=root)
print(f'Tarski em http://127.0.0.1:{port}/')
http.server.ThreadingHTTPServer(('127.0.0.1', port), handler).serve_forever()
