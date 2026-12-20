-- Capa: o yin-yang digitalizado. Cada célula de uma grade é um bit, calculado a partir da
-- geometria do símbolo: 1 na metade clara (yang), 0 na escura (yin).
local N = 45            -- células por lado (ímpar: há uma célula central)
local s = 0.31          -- lado da célula, em cm
local R = N / 2
local c = (N - 1) / 2
local function dist(x, y, cx, cy) return math.sqrt((x - cx)^2 + (y - cy)^2) end
for i = 0, N - 1 do
  for j = 0, N - 1 do
    local x, y = j - c, c - i
    if math.sqrt(x * x + y * y) <= R - 0.3 then
      local d1, d2 = dist(x, y, 0, R / 2), dist(x, y, 0, -R / 2)
      -- escuro: metade direita, mais o círculo de baixo (menos o seu olho),
      -- mais o olho do círculo de cima
      local escuro = (d1 < R / 7) or
        (not (d2 < R / 7) and (d2 < R / 2 or (x > 0 and d1 >= R / 2)))
      tex.sprint(string.format("\\node[text=%s, font=\\capabit] at (%.3fcm, %.3fcm) {%s};",
        escuro and "capayin" or "capayang", x * s, y * s, escuro and "0" or "1"))
    end
  end
end
