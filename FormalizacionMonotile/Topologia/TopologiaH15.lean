import FormalizacionMonotile.Topologia.Base

/-! # TopologiaH15

Generado por `scripts/generar_topologia_z12.py`; `--verificar` lo regenera y
compara. No editar a mano.

Layout de entrada: `LAYOUT_H15_77_Z12.json` (`sha256` `f6f0d2c4a08d03adec9b432d7770d2bfb880ca2c22404878e690c83357c214db`).
Complejo subdividido: `V = 530`, `E = 606`, `F = 77`, `chi = 1`,
`1` componente(s) de frontera (`174` aristas), `37`
uniones en T y aristas de incidencia 1 o 2. El layout H15 (encaje `rot6` de la ficha 57) es un disco: una sola frontera y `chi = 1`.

Las coordenadas se guardan en unidades de 26 (todas las del layout son
multiplos de 26) y desplazadas a un marco no negativo, para que el kernel
compare numeros naturales pequenos; `coordDe` las reescala y deshace el
desplazamiento, de modo que `onSeg` sigue siendo la geometria exacta.

Reparto de coste. `getN`/`getG` son lineales y `histograma` sobre listas
rehace una lista de `E` celdas por cada arista de cara: en la corona (790
vertices, 891 aristas, 1 379 apariciones) eso costaba decenas de minutos. Aqui
las tablas grandes (coordenadas, extremos, incidencias, marca y arbol BFS)
viven en `Mapa`, un arbol equilibrado con lectura `O(log E)`. El recuento de
incidencias inserta cada arista de cara una vez en el arbol y la tabla literal
se compara nodo a nodo; el resto de propiedades son pasadas estructurales
lineales.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace TopologiaH15

open HatP1
open TopologiaZ12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Escala del layout: las coordenadas emitidas son las reales divididas por 26. -/
def ESC : Nat := 26

/-- Desplazamiento de las coordenadas emitidas: `coords` guarda `p - (MX, MY)`,
que ya es no negativo, y `coordDe` deshace el desplazamiento. -/
def MX : Int := (-208 : Int)
def MY : Int := (-702 : Int)

/-- Vertices del complejo, en orden estrictamente creciente tras desplazar. -/
def coords : List (Nat × Nat) := [
  (0, 29),
  (0, 31),
  (2, 29),
  (2, 33),
  (3, 30),
  (3, 32),
  (3, 36),
  (4, 35),
  (6, 15),
  (6, 17),
  (6, 27),
  (6, 29),
  (6, 33),
  (6, 35),
  (6, 37),
  (8, 15),
  (8, 19),
  (8, 27),
  (8, 31),
  (9, 16),
  (9, 18),
  (9, 22),
  (9, 28),
  (9, 30),
  (9, 32),
  (9, 36),
  (10, 13),
  (10, 21),
  (10, 25),
  (10, 33),
  (10, 37),
  (12, 11),
  (12, 13),
  (12, 15),
  (12, 19),
  (12, 21),
  (12, 23),
  (12, 25),
  (12, 27),
  (12, 31),
  (12, 33),
  (12, 35),
  (12, 37),
  (12, 39),
  (14, 17),
  (14, 29),
  (14, 33),
  (14, 37),
  (14, 41),
  (15, 10),
  (15, 12),
  (15, 16),
  (15, 18),
  (15, 22),
  (15, 24),
  (15, 28),
  (15, 30),
  (15, 32),
  (15, 36),
  (15, 38),
  (15, 40),
  (15, 44),
  (16, 11),
  (16, 15),
  (16, 19),
  (16, 23),
  (16, 27),
  (16, 43),
  (18, 13),
  (18, 15),
  (18, 17),
  (18, 19),
  (18, 21),
  (18, 25),
  (18, 27),
  (18, 29),
  (18, 33),
  (18, 35),
  (18, 37),
  (18, 41),
  (18, 43),
  (18, 45),
  (20, 23),
  (20, 27),
  (20, 31),
  (20, 35),
  (20, 39),
  (21, 12),
  (21, 14),
  (21, 18),
  (21, 22),
  (21, 24),
  (21, 28),
  (21, 30),
  (21, 32),
  (21, 34),
  (21, 38),
  (21, 40),
  (21, 44),
  (22, 13),
  (22, 17),
  (22, 21),
  (22, 33),
  (22, 41),
  (22, 45),
  (24, 15),
  (24, 17),
  (24, 19),
  (24, 21),
  (24, 23),
  (24, 25),
  (24, 27),
  (24, 31),
  (24, 33),
  (24, 35),
  (24, 37),
  (24, 39),
  (24, 41),
  (24, 43),
  (26, 13),
  (26, 17),
  (26, 25),
  (26, 29),
  (26, 37),
  (26, 41),
  (26, 45),
  (27, 14),
  (27, 18),
  (27, 20),
  (27, 24),
  (27, 26),
  (27, 28),
  (27, 30),
  (27, 34),
  (27, 36),
  (27, 40),
  (27, 44),
  (27, 46),
  (28, 19),
  (28, 23),
  (28, 31),
  (28, 35),
  (30, 11),
  (30, 13),
  (30, 15),
  (30, 17),
  (30, 21),
  (30, 23),
  (30, 25),
  (30, 29),
  (30, 31),
  (30, 33),
  (30, 37),
  (30, 39),
  (30, 41),
  (30, 43),
  (30, 45),
  (30, 47),
  (30, 49),
  (32, 11),
  (32, 15),
  (32, 27),
  (32, 31),
  (32, 35),
  (32, 39),
  (32, 43),
  (32, 47),
  (32, 51),
  (33, 12),
  (33, 14),
  (33, 18),
  (33, 20),
  (33, 22),
  (33, 26),
  (33, 28),
  (33, 30),
  (33, 34),
  (33, 36),
  (33, 40),
  (33, 42),
  (33, 46),
  (33, 48),
  (33, 50),
  (33, 54),
  (34, 9),
  (34, 17),
  (34, 21),
  (34, 25),
  (34, 41),
  (34, 53),
  (36, 7),
  (36, 9),
  (36, 11),
  (36, 15),
  (36, 17),
  (36, 19),
  (36, 21),
  (36, 23),
  (36, 25),
  (36, 27),
  (36, 31),
  (36, 33),
  (36, 35),
  (36, 37),
  (36, 39),
  (36, 43),
  (36, 45),
  (36, 47),
  (36, 51),
  (36, 53),
  (36, 55),
  (38, 13),
  (38, 17),
  (38, 21),
  (38, 25),
  (38, 29),
  (38, 33),
  (38, 37),
  (38, 45),
  (38, 49),
  (39, 6),
  (39, 8),
  (39, 12),
  (39, 14),
  (39, 18),
  (39, 22),
  (39, 26),
  (39, 28),
  (39, 30),
  (39, 34),
  (39, 36),
  (39, 40),
  (39, 42),
  (39, 44),
  (39, 48),
  (39, 50),
  (39, 54),
  (40, 7),
  (40, 11),
  (40, 31),
  (40, 39),
  (40, 43),
  (40, 51),
  (40, 55),
  (42, 9),
  (42, 11),
  (42, 13),
  (42, 15),
  (42, 17),
  (42, 19),
  (42, 21),
  (42, 23),
  (42, 25),
  (42, 29),
  (42, 31),
  (42, 33),
  (42, 37),
  (42, 39),
  (42, 41),
  (42, 43),
  (42, 45),
  (42, 47),
  (42, 49),
  (42, 51),
  (42, 53),
  (44, 7),
  (44, 11),
  (44, 15),
  (44, 19),
  (44, 23),
  (44, 27),
  (44, 35),
  (44, 47),
  (44, 51),
  (44, 55),
  (45, 8),
  (45, 12),
  (45, 16),
  (45, 18),
  (45, 22),
  (45, 24),
  (45, 26),
  (45, 28),
  (45, 30),
  (45, 34),
  (45, 36),
  (45, 40),
  (45, 44),
  (45, 46),
  (45, 50),
  (45, 54),
  (45, 56),
  (46, 17),
  (46, 29),
  (46, 33),
  (46, 37),
  (46, 41),
  (46, 45),
  (48, 7),
  (48, 9),
  (48, 11),
  (48, 13),
  (48, 15),
  (48, 19),
  (48, 21),
  (48, 23),
  (48, 27),
  (48, 29),
  (48, 31),
  (48, 33),
  (48, 35),
  (48, 37),
  (48, 39),
  (48, 41),
  (48, 43),
  (48, 47),
  (48, 49),
  (48, 51),
  (48, 53),
  (48, 55),
  (50, 9),
  (50, 13),
  (50, 21),
  (50, 25),
  (50, 41),
  (50, 45),
  (50, 49),
  (50, 53),
  (51, 8),
  (51, 10),
  (51, 12),
  (51, 16),
  (51, 18),
  (51, 20),
  (51, 24),
  (51, 26),
  (51, 30),
  (51, 34),
  (51, 38),
  (51, 40),
  (51, 44),
  (51, 46),
  (51, 50),
  (52, 7),
  (52, 15),
  (52, 19),
  (52, 27),
  (52, 31),
  (52, 35),
  (52, 39),
  (52, 51),
  (54, 5),
  (54, 7),
  (54, 9),
  (54, 13),
  (54, 15),
  (54, 17),
  (54, 19),
  (54, 21),
  (54, 23),
  (54, 25),
  (54, 27),
  (54, 29),
  (54, 31),
  (54, 33),
  (54, 35),
  (54, 37),
  (54, 41),
  (54, 43),
  (54, 45),
  (54, 47),
  (54, 49),
  (56, 11),
  (56, 23),
  (56, 27),
  (56, 31),
  (56, 35),
  (56, 43),
  (56, 47),
  (57, 4),
  (57, 6),
  (57, 10),
  (57, 12),
  (57, 16),
  (57, 20),
  (57, 22),
  (57, 26),
  (57, 30),
  (57, 32),
  (57, 34),
  (57, 38),
  (57, 40),
  (57, 46),
  (58, 5),
  (58, 9),
  (58, 13),
  (58, 17),
  (58, 21),
  (58, 37),
  (58, 41),
  (60, 7),
  (60, 9),
  (60, 11),
  (60, 13),
  (60, 15),
  (60, 17),
  (60, 19),
  (60, 23),
  (60, 25),
  (60, 27),
  (60, 29),
  (60, 31),
  (60, 39),
  (60, 41),
  (62, 17),
  (62, 21),
  (62, 25),
  (62, 29),
  (63, 6),
  (63, 8),
  (63, 12),
  (63, 16),
  (63, 20),
  (63, 22),
  (63, 26),
  (64, 7),
  (64, 11),
  (64, 15),
  (64, 27),
  (66, 9),
  (66, 11),
  (66, 13),
  (66, 15),
  (66, 17),
  (66, 19),
  (66, 21),
  (66, 23),
  (66, 25),
  (68, 7),
  (68, 11),
  (68, 19),
  (68, 23),
  (69, 8),
  (69, 12),
  (69, 14),
  (69, 16),
  (69, 22),
  (70, 13),
  (70, 17),
  (71, 16),
  (71, 18),
  (72, 5),
  (72, 7),
  (72, 9),
  (72, 11),
  (72, 15),
  (73, 16),
  (73, 20),
  (74, 5),
  (74, 9),
  (74, 15),
  (74, 19),
  (74, 21),
  (75, 6),
  (75, 8),
  (75, 12),
  (75, 14),
  (76, 3),
  (76, 11),
  (76, 15),
  (77, 16),
  (77, 18),
  (77, 20),
  (78, 1),
  (78, 3),
  (78, 5),
  (78, 9),
  (78, 11),
  (78, 13),
  (78, 15),
  (79, 18),
  (80, 7),
  (80, 11),
  (80, 15),
  (81, 0),
  (81, 2),
  (81, 6),
  (81, 8),
  (81, 12),
  (81, 16),
  (82, 1),
  (82, 5),
  (84, 3),
  (84, 5),
  (84, 7),
  (84, 9),
  (84, 11),
  (84, 13),
  (84, 15),
  (86, 1),
  (86, 5),
  (86, 9),
  (86, 13),
  (86, 17),
  (87, 2),
  (87, 6),
  (87, 10),
  (87, 12),
  (87, 16),
  (87, 18),
  (88, 11),
  (90, 1),
  (90, 3),
  (90, 5),
  (90, 7),
  (90, 9),
  (90, 13),
  (90, 15),
  (90, 17),
  (92, 3),
  (92, 7),
  (92, 15),
  (93, 2),
  (93, 6),
  (93, 10),
  (93, 12),
  (94, 9),
  (94, 13),
  (96, 11),
  (96, 13)]

/-- Las mismas coordenadas como tabla de acceso logaritmico. -/
def coordsMapa : Mapa (Nat × Nat) := (Mapa.nodo 265
  (Mapa.nodo 132
    (Mapa.nodo 66
      (Mapa.nodo 33
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (0, 29) Mapa.hoja) (0, 31) Mapa.hoja) (2, 29) (Mapa.nodo 0 Mapa.hoja (2, 33) Mapa.hoja)) (3, 30) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (3, 32) Mapa.hoja) (3, 36) (Mapa.nodo 0 Mapa.hoja (4, 35) Mapa.hoja)))
            (6, 15)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (6, 17) Mapa.hoja) (6, 27) (Mapa.nodo 0 Mapa.hoja (6, 29) Mapa.hoja)) (6, 33) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (6, 35) Mapa.hoja) (6, 37) (Mapa.nodo 0 Mapa.hoja (8, 15) Mapa.hoja))))
          (8, 19)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (8, 27) Mapa.hoja) (8, 31) Mapa.hoja) (9, 16) (Mapa.nodo 0 Mapa.hoja (9, 18) Mapa.hoja)) (9, 22) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (9, 28) Mapa.hoja) (9, 30) (Mapa.nodo 0 Mapa.hoja (9, 32) Mapa.hoja)))
            (9, 36)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (10, 13) Mapa.hoja) (10, 21) (Mapa.nodo 0 Mapa.hoja (10, 25) Mapa.hoja)) (10, 33) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (10, 37) Mapa.hoja) (12, 11) (Mapa.nodo 0 Mapa.hoja (12, 13) Mapa.hoja)))))
        (12, 15)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (12, 19) Mapa.hoja) (12, 21) Mapa.hoja) (12, 23) (Mapa.nodo 0 Mapa.hoja (12, 25) Mapa.hoja)) (12, 27) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (12, 31) Mapa.hoja) (12, 33) (Mapa.nodo 0 Mapa.hoja (12, 35) Mapa.hoja)))
            (12, 37)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (12, 39) Mapa.hoja) (14, 17) (Mapa.nodo 0 Mapa.hoja (14, 29) Mapa.hoja)) (14, 33) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (14, 37) Mapa.hoja) (14, 41) (Mapa.nodo 0 Mapa.hoja (15, 10) Mapa.hoja))))
          (15, 12)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 16) Mapa.hoja) (15, 18) (Mapa.nodo 0 Mapa.hoja (15, 22) Mapa.hoja)) (15, 24) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 28) Mapa.hoja) (15, 30) (Mapa.nodo 0 Mapa.hoja (15, 32) Mapa.hoja)))
            (15, 36)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 38) Mapa.hoja) (15, 40) (Mapa.nodo 0 Mapa.hoja (15, 44) Mapa.hoja)) (16, 11) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (16, 15) Mapa.hoja) (16, 19) (Mapa.nodo 0 Mapa.hoja (16, 23) Mapa.hoja))))))
      (16, 27)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (16, 43) Mapa.hoja) (18, 13) Mapa.hoja) (18, 15) (Mapa.nodo 0 Mapa.hoja (18, 17) Mapa.hoja)) (18, 19) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (18, 21) Mapa.hoja) (18, 25) (Mapa.nodo 0 Mapa.hoja (18, 27) Mapa.hoja)))
            (18, 29)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (18, 33) Mapa.hoja) (18, 35) (Mapa.nodo 0 Mapa.hoja (18, 37) Mapa.hoja)) (18, 41) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (18, 43) Mapa.hoja) (18, 45) (Mapa.nodo 0 Mapa.hoja (20, 23) Mapa.hoja))))
          (20, 27)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (20, 31) Mapa.hoja) (20, 35) (Mapa.nodo 0 Mapa.hoja (20, 39) Mapa.hoja)) (21, 12) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 14) Mapa.hoja) (21, 18) (Mapa.nodo 0 Mapa.hoja (21, 22) Mapa.hoja)))
            (21, 24)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 28) Mapa.hoja) (21, 30) (Mapa.nodo 0 Mapa.hoja (21, 32) Mapa.hoja)) (21, 34) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 38) Mapa.hoja) (21, 40) (Mapa.nodo 0 Mapa.hoja (21, 44) Mapa.hoja)))))
        (22, 13)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (22, 17) Mapa.hoja) (22, 21) Mapa.hoja) (22, 33) (Mapa.nodo 0 Mapa.hoja (22, 41) Mapa.hoja)) (22, 45) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (24, 15) Mapa.hoja) (24, 17) (Mapa.nodo 0 Mapa.hoja (24, 19) Mapa.hoja)))
            (24, 21)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (24, 23) Mapa.hoja) (24, 25) (Mapa.nodo 0 Mapa.hoja (24, 27) Mapa.hoja)) (24, 31) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (24, 33) Mapa.hoja) (24, 35) (Mapa.nodo 0 Mapa.hoja (24, 37) Mapa.hoja))))
          (24, 39)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (24, 41) Mapa.hoja) (24, 43) (Mapa.nodo 0 Mapa.hoja (26, 13) Mapa.hoja)) (26, 17) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (26, 25) Mapa.hoja) (26, 29) (Mapa.nodo 0 Mapa.hoja (26, 37) Mapa.hoja)))
            (26, 41)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (26, 45) Mapa.hoja) (27, 14) (Mapa.nodo 0 Mapa.hoja (27, 18) Mapa.hoja)) (27, 20) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (27, 24) Mapa.hoja) (27, 26) (Mapa.nodo 0 Mapa.hoja (27, 28) Mapa.hoja)))))))
    (27, 30)
    (Mapa.nodo 66
      (Mapa.nodo 33
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (27, 34) Mapa.hoja) (27, 36) Mapa.hoja) (27, 40) (Mapa.nodo 0 Mapa.hoja (27, 44) Mapa.hoja)) (27, 46) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (28, 19) Mapa.hoja) (28, 23) (Mapa.nodo 0 Mapa.hoja (28, 31) Mapa.hoja)))
            (28, 35)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (30, 11) Mapa.hoja) (30, 13) (Mapa.nodo 0 Mapa.hoja (30, 15) Mapa.hoja)) (30, 17) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (30, 21) Mapa.hoja) (30, 23) (Mapa.nodo 0 Mapa.hoja (30, 25) Mapa.hoja))))
          (30, 29)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (30, 31) Mapa.hoja) (30, 33) Mapa.hoja) (30, 37) (Mapa.nodo 0 Mapa.hoja (30, 39) Mapa.hoja)) (30, 41) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (30, 43) Mapa.hoja) (30, 45) (Mapa.nodo 0 Mapa.hoja (30, 47) Mapa.hoja)))
            (30, 49)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (32, 11) Mapa.hoja) (32, 15) (Mapa.nodo 0 Mapa.hoja (32, 27) Mapa.hoja)) (32, 31) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (32, 35) Mapa.hoja) (32, 39) (Mapa.nodo 0 Mapa.hoja (32, 43) Mapa.hoja)))))
        (32, 47)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (32, 51) Mapa.hoja) (33, 12) Mapa.hoja) (33, 14) (Mapa.nodo 0 Mapa.hoja (33, 18) Mapa.hoja)) (33, 20) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (33, 22) Mapa.hoja) (33, 26) (Mapa.nodo 0 Mapa.hoja (33, 28) Mapa.hoja)))
            (33, 30)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (33, 34) Mapa.hoja) (33, 36) (Mapa.nodo 0 Mapa.hoja (33, 40) Mapa.hoja)) (33, 42) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (33, 46) Mapa.hoja) (33, 48) (Mapa.nodo 0 Mapa.hoja (33, 50) Mapa.hoja))))
          (33, 54)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (34, 9) Mapa.hoja) (34, 17) (Mapa.nodo 0 Mapa.hoja (34, 21) Mapa.hoja)) (34, 25) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (34, 41) Mapa.hoja) (34, 53) (Mapa.nodo 0 Mapa.hoja (36, 7) Mapa.hoja)))
            (36, 9)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 11) Mapa.hoja) (36, 15) (Mapa.nodo 0 Mapa.hoja (36, 17) Mapa.hoja)) (36, 19) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 21) Mapa.hoja) (36, 23) (Mapa.nodo 0 Mapa.hoja (36, 25) Mapa.hoja))))))
      (36, 27)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 31) Mapa.hoja) (36, 33) Mapa.hoja) (36, 35) (Mapa.nodo 0 Mapa.hoja (36, 37) Mapa.hoja)) (36, 39) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 43) Mapa.hoja) (36, 45) (Mapa.nodo 0 Mapa.hoja (36, 47) Mapa.hoja)))
            (36, 51)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 53) Mapa.hoja) (36, 55) (Mapa.nodo 0 Mapa.hoja (38, 13) Mapa.hoja)) (38, 17) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (38, 21) Mapa.hoja) (38, 25) (Mapa.nodo 0 Mapa.hoja (38, 29) Mapa.hoja))))
          (38, 33)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (38, 37) Mapa.hoja) (38, 45) (Mapa.nodo 0 Mapa.hoja (38, 49) Mapa.hoja)) (39, 6) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (39, 8) Mapa.hoja) (39, 12) (Mapa.nodo 0 Mapa.hoja (39, 14) Mapa.hoja)))
            (39, 18)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (39, 22) Mapa.hoja) (39, 26) (Mapa.nodo 0 Mapa.hoja (39, 28) Mapa.hoja)) (39, 30) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (39, 34) Mapa.hoja) (39, 36) (Mapa.nodo 0 Mapa.hoja (39, 40) Mapa.hoja)))))
        (39, 42)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (39, 44) Mapa.hoja) (39, 48) Mapa.hoja) (39, 50) (Mapa.nodo 0 Mapa.hoja (39, 54) Mapa.hoja)) (40, 7) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (40, 11) Mapa.hoja) (40, 31) (Mapa.nodo 0 Mapa.hoja (40, 39) Mapa.hoja)))
            (40, 43)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (40, 51) Mapa.hoja) (40, 55) (Mapa.nodo 0 Mapa.hoja (42, 9) Mapa.hoja)) (42, 11) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 13) Mapa.hoja) (42, 15) (Mapa.nodo 0 Mapa.hoja (42, 17) Mapa.hoja))))
          (42, 19)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 21) Mapa.hoja) (42, 23) (Mapa.nodo 0 Mapa.hoja (42, 25) Mapa.hoja)) (42, 29) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 31) Mapa.hoja) (42, 33) (Mapa.nodo 0 Mapa.hoja (42, 37) Mapa.hoja)))
            (42, 39)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 41) Mapa.hoja) (42, 43) (Mapa.nodo 0 Mapa.hoja (42, 45) Mapa.hoja)) (42, 47) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 49) Mapa.hoja) (42, 51) (Mapa.nodo 0 Mapa.hoja (42, 53) Mapa.hoja))))))))
  (44, 7)
  (Mapa.nodo 132
    (Mapa.nodo 66
      (Mapa.nodo 33
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (44, 11) Mapa.hoja) (44, 15) Mapa.hoja) (44, 19) (Mapa.nodo 0 Mapa.hoja (44, 23) Mapa.hoja)) (44, 27) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (44, 35) Mapa.hoja) (44, 47) (Mapa.nodo 0 Mapa.hoja (44, 51) Mapa.hoja)))
            (44, 55)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 8) Mapa.hoja) (45, 12) (Mapa.nodo 0 Mapa.hoja (45, 16) Mapa.hoja)) (45, 18) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 22) Mapa.hoja) (45, 24) (Mapa.nodo 0 Mapa.hoja (45, 26) Mapa.hoja))))
          (45, 28)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 30) Mapa.hoja) (45, 34) Mapa.hoja) (45, 36) (Mapa.nodo 0 Mapa.hoja (45, 40) Mapa.hoja)) (45, 44) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 46) Mapa.hoja) (45, 50) (Mapa.nodo 0 Mapa.hoja (45, 54) Mapa.hoja)))
            (45, 56)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (46, 17) Mapa.hoja) (46, 29) (Mapa.nodo 0 Mapa.hoja (46, 33) Mapa.hoja)) (46, 37) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (46, 41) Mapa.hoja) (46, 45) (Mapa.nodo 0 Mapa.hoja (48, 7) Mapa.hoja)))))
        (48, 9)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 11) Mapa.hoja) (48, 13) Mapa.hoja) (48, 15) (Mapa.nodo 0 Mapa.hoja (48, 19) Mapa.hoja)) (48, 21) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 23) Mapa.hoja) (48, 27) (Mapa.nodo 0 Mapa.hoja (48, 29) Mapa.hoja)))
            (48, 31)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 33) Mapa.hoja) (48, 35) (Mapa.nodo 0 Mapa.hoja (48, 37) Mapa.hoja)) (48, 39) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 41) Mapa.hoja) (48, 43) (Mapa.nodo 0 Mapa.hoja (48, 47) Mapa.hoja))))
          (48, 49)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 51) Mapa.hoja) (48, 53) (Mapa.nodo 0 Mapa.hoja (48, 55) Mapa.hoja)) (50, 9) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (50, 13) Mapa.hoja) (50, 21) (Mapa.nodo 0 Mapa.hoja (50, 25) Mapa.hoja)))
            (50, 41)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (50, 45) Mapa.hoja) (50, 49) (Mapa.nodo 0 Mapa.hoja (50, 53) Mapa.hoja)) (51, 8) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 10) Mapa.hoja) (51, 12) (Mapa.nodo 0 Mapa.hoja (51, 16) Mapa.hoja))))))
      (51, 18)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 20) Mapa.hoja) (51, 24) Mapa.hoja) (51, 26) (Mapa.nodo 0 Mapa.hoja (51, 30) Mapa.hoja)) (51, 34) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 38) Mapa.hoja) (51, 40) (Mapa.nodo 0 Mapa.hoja (51, 44) Mapa.hoja)))
            (51, 46)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 50) Mapa.hoja) (52, 7) (Mapa.nodo 0 Mapa.hoja (52, 15) Mapa.hoja)) (52, 19) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (52, 27) Mapa.hoja) (52, 31) (Mapa.nodo 0 Mapa.hoja (52, 35) Mapa.hoja))))
          (52, 39)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (52, 51) Mapa.hoja) (54, 5) (Mapa.nodo 0 Mapa.hoja (54, 7) Mapa.hoja)) (54, 9) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (54, 13) Mapa.hoja) (54, 15) (Mapa.nodo 0 Mapa.hoja (54, 17) Mapa.hoja)))
            (54, 19)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (54, 21) Mapa.hoja) (54, 23) (Mapa.nodo 0 Mapa.hoja (54, 25) Mapa.hoja)) (54, 27) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (54, 29) Mapa.hoja) (54, 31) (Mapa.nodo 0 Mapa.hoja (54, 33) Mapa.hoja)))))
        (54, 35)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (54, 37) Mapa.hoja) (54, 41) Mapa.hoja) (54, 43) (Mapa.nodo 0 Mapa.hoja (54, 45) Mapa.hoja)) (54, 47) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (54, 49) Mapa.hoja) (56, 11) (Mapa.nodo 0 Mapa.hoja (56, 23) Mapa.hoja)))
            (56, 27)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (56, 31) Mapa.hoja) (56, 35) (Mapa.nodo 0 Mapa.hoja (56, 43) Mapa.hoja)) (56, 47) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 4) Mapa.hoja) (57, 6) (Mapa.nodo 0 Mapa.hoja (57, 10) Mapa.hoja))))
          (57, 12)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 16) Mapa.hoja) (57, 20) (Mapa.nodo 0 Mapa.hoja (57, 22) Mapa.hoja)) (57, 26) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 30) Mapa.hoja) (57, 32) (Mapa.nodo 0 Mapa.hoja (57, 34) Mapa.hoja)))
            (57, 38)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 40) Mapa.hoja) (57, 46) (Mapa.nodo 0 Mapa.hoja (58, 5) Mapa.hoja)) (58, 9) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (58, 13) Mapa.hoja) (58, 17) (Mapa.nodo 0 Mapa.hoja (58, 21) Mapa.hoja)))))))
    (58, 37)
    (Mapa.nodo 65
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (58, 41) Mapa.hoja) (60, 7) Mapa.hoja) (60, 9) (Mapa.nodo 0 Mapa.hoja (60, 11) Mapa.hoja)) (60, 13) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (60, 15) Mapa.hoja) (60, 17) (Mapa.nodo 0 Mapa.hoja (60, 19) Mapa.hoja)))
            (60, 23)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (60, 25) Mapa.hoja) (60, 27) (Mapa.nodo 0 Mapa.hoja (60, 29) Mapa.hoja)) (60, 31) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (60, 39) Mapa.hoja) (60, 41) (Mapa.nodo 0 Mapa.hoja (62, 17) Mapa.hoja))))
          (62, 21)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (62, 25) Mapa.hoja) (62, 29) (Mapa.nodo 0 Mapa.hoja (63, 6) Mapa.hoja)) (63, 8) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 12) Mapa.hoja) (63, 16) (Mapa.nodo 0 Mapa.hoja (63, 20) Mapa.hoja)))
            (63, 22)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 26) Mapa.hoja) (64, 7) (Mapa.nodo 0 Mapa.hoja (64, 11) Mapa.hoja)) (64, 15) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (64, 27) Mapa.hoja) (66, 9) (Mapa.nodo 0 Mapa.hoja (66, 11) Mapa.hoja)))))
        (66, 13)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (66, 15) Mapa.hoja) (66, 17) Mapa.hoja) (66, 19) (Mapa.nodo 0 Mapa.hoja (66, 21) Mapa.hoja)) (66, 23) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (66, 25) Mapa.hoja) (68, 7) (Mapa.nodo 0 Mapa.hoja (68, 11) Mapa.hoja)))
            (68, 19)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (68, 23) Mapa.hoja) (69, 8) (Mapa.nodo 0 Mapa.hoja (69, 12) Mapa.hoja)) (69, 14) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (69, 16) Mapa.hoja) (69, 22) (Mapa.nodo 0 Mapa.hoja (70, 13) Mapa.hoja))))
          (70, 17)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (71, 16) Mapa.hoja) (71, 18) (Mapa.nodo 0 Mapa.hoja (72, 5) Mapa.hoja)) (72, 7) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (72, 9) Mapa.hoja) (72, 11) (Mapa.nodo 0 Mapa.hoja (72, 15) Mapa.hoja)))
            (73, 16)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (73, 20) Mapa.hoja) (74, 5) (Mapa.nodo 0 Mapa.hoja (74, 9) Mapa.hoja)) (74, 15) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (74, 19) Mapa.hoja) (74, 21) (Mapa.nodo 0 Mapa.hoja (75, 6) Mapa.hoja))))))
      (75, 8)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (75, 12) Mapa.hoja) (75, 14) Mapa.hoja) (76, 3) (Mapa.nodo 0 Mapa.hoja (76, 11) Mapa.hoja)) (76, 15) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (77, 16) Mapa.hoja) (77, 18) (Mapa.nodo 0 Mapa.hoja (77, 20) Mapa.hoja)))
            (78, 1)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (78, 3) Mapa.hoja) (78, 5) (Mapa.nodo 0 Mapa.hoja (78, 9) Mapa.hoja)) (78, 11) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (78, 13) Mapa.hoja) (78, 15) (Mapa.nodo 0 Mapa.hoja (79, 18) Mapa.hoja))))
          (80, 7)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (80, 11) Mapa.hoja) (80, 15) (Mapa.nodo 0 Mapa.hoja (81, 0) Mapa.hoja)) (81, 2) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (81, 6) Mapa.hoja) (81, 8) (Mapa.nodo 0 Mapa.hoja (81, 12) Mapa.hoja)))
            (81, 16)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (82, 1) Mapa.hoja) (82, 5) (Mapa.nodo 0 Mapa.hoja (84, 3) Mapa.hoja)) (84, 5) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (84, 7) Mapa.hoja) (84, 9) (Mapa.nodo 0 Mapa.hoja (84, 11) Mapa.hoja)))))
        (84, 13)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (84, 15) Mapa.hoja) (86, 1) Mapa.hoja) (86, 5) (Mapa.nodo 0 Mapa.hoja (86, 9) Mapa.hoja)) (86, 13) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (86, 17) Mapa.hoja) (87, 2) (Mapa.nodo 0 Mapa.hoja (87, 6) Mapa.hoja)))
            (87, 10)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (87, 12) Mapa.hoja) (87, 16) (Mapa.nodo 0 Mapa.hoja (87, 18) Mapa.hoja)) (88, 11) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (90, 1) Mapa.hoja) (90, 3) (Mapa.nodo 0 Mapa.hoja (90, 5) Mapa.hoja))))
          (90, 7)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (90, 9) Mapa.hoja) (90, 13) (Mapa.nodo 0 Mapa.hoja (90, 15) Mapa.hoja)) (90, 17) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (92, 3) Mapa.hoja) (92, 7) (Mapa.nodo 0 Mapa.hoja (92, 15) Mapa.hoja)))
            (93, 2)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (93, 6) Mapa.hoja) (93, 10) (Mapa.nodo 0 Mapa.hoja (93, 12) Mapa.hoja)) (94, 9) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (94, 13) Mapa.hoja) (96, 11) (Mapa.nodo 0 Mapa.hoja (96, 13) Mapa.hoja)))))))))

/-- Extremos de cada arista, como tabla de acceso logaritmico. -/
def aristasMapa : Mapa (Nat × Nat) := (Mapa.nodo 303
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (0, 1) Mapa.hoja) (0, 2) Mapa.hoja) (1, 5) (Mapa.nodo 0 Mapa.hoja (2, 4) Mapa.hoja)) (3, 5) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (3, 7) Mapa.hoja) (4, 11) Mapa.hoja) (6, 7) (Mapa.nodo 0 Mapa.hoja (6, 14) Mapa.hoja)))
            (7, 13)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (8, 9) Mapa.hoja) (8, 15) Mapa.hoja) (9, 20) (Mapa.nodo 0 Mapa.hoja (10, 11) Mapa.hoja)) (10, 17) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (11, 23) Mapa.hoja) (12, 13) (Mapa.nodo 0 Mapa.hoja (12, 24) Mapa.hoja))))
          (14, 25)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 19) Mapa.hoja) (15, 26) Mapa.hoja) (16, 20) (Mapa.nodo 0 Mapa.hoja (16, 27) Mapa.hoja)) (17, 22) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (17, 28) Mapa.hoja) (18, 23) Mapa.hoja) (18, 24) (Mapa.nodo 0 Mapa.hoja (19, 33) Mapa.hoja)))
            (21, 27)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 36) Mapa.hoja) (22, 38) Mapa.hoja) (24, 29) (Mapa.nodo 0 Mapa.hoja (25, 30) Mapa.hoja)) (26, 32) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (27, 35) Mapa.hoja) (28, 37) (Mapa.nodo 0 Mapa.hoja (29, 40) Mapa.hoja)))))
        (30, 42)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (31, 32) Mapa.hoja) (31, 49) Mapa.hoja) (33, 51) (Mapa.nodo 0 Mapa.hoja (34, 35) Mapa.hoja)) (34, 52) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 37) Mapa.hoja) (36, 53) Mapa.hoja) (38, 55) (Mapa.nodo 0 Mapa.hoja (39, 40) Mapa.hoja)))
            (39, 56)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (40, 41) Mapa.hoja) (40, 46) Mapa.hoja) (41, 58) (Mapa.nodo 0 Mapa.hoja (42, 43) Mapa.hoja)) (42, 47) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (43, 60) Mapa.hoja) (44, 51) (Mapa.nodo 0 Mapa.hoja (44, 52) Mapa.hoja))))
          (45, 55)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 56) Mapa.hoja) (46, 57) Mapa.hoja) (47, 58) (Mapa.nodo 0 Mapa.hoja (47, 59) Mapa.hoja)) (48, 60) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 67) Mapa.hoja) (49, 62) Mapa.hoja) (50, 62) (Mapa.nodo 0 Mapa.hoja (50, 68) Mapa.hoja)))
            (51, 63)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (52, 64) Mapa.hoja) (52, 70) Mapa.hoja) (53, 65) (Mapa.nodo 0 Mapa.hoja (54, 65) Mapa.hoja)) (54, 73) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (55, 66) Mapa.hoja) (57, 76) (Mapa.nodo 0 Mapa.hoja (59, 78) Mapa.hoja))))))
      (61, 67)
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (61, 81) Mapa.hoja) (63, 69) Mapa.hoja) (64, 71) (Mapa.nodo 0 Mapa.hoja (65, 82) Mapa.hoja)) (66, 74) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (67, 80) Mapa.hoja) (68, 69) Mapa.hoja) (68, 87) (Mapa.nodo 0 Mapa.hoja (70, 89) Mapa.hoja)))
            (71, 72)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (72, 90) Mapa.hoja) (73, 74) Mapa.hoja) (74, 75) (Mapa.nodo 0 Mapa.hoja (74, 83) Mapa.hoja)) (75, 93) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (76, 94) Mapa.hoja) (77, 78) (Mapa.nodo 0 Mapa.hoja (77, 85) Mapa.hoja))))
          (78, 96)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (79, 80) Mapa.hoja) (79, 97) Mapa.hoja) (81, 98) (Mapa.nodo 0 Mapa.hoja (82, 90) Mapa.hoja)) (82, 91) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (83, 92) Mapa.hoja) (84, 93) Mapa.hoja) (84, 94) (Mapa.nodo 0 Mapa.hoja (85, 95) Mapa.hoja)))
            (86, 96)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (86, 97) Mapa.hoja) (87, 99) Mapa.hoja) (88, 99) (Mapa.nodo 0 Mapa.hoja (88, 105) Mapa.hoja)) (89, 100) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (90, 101) Mapa.hoja) (91, 109) (Mapa.nodo 0 Mapa.hoja (92, 111) Mapa.hoja)))))
        (94, 102)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (95, 102) Mapa.hoja) (95, 114) Mapa.hoja) (97, 103) (Mapa.nodo 0 Mapa.hoja (97, 116) Mapa.hoja)) (98, 104) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (99, 119) Mapa.hoja) (100, 106) Mapa.hoja) (101, 108) (Mapa.nodo 0 Mapa.hoja (102, 113) Mapa.hoja)))
            (103, 117)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (104, 125) Mapa.hoja) (105, 106) Mapa.hoja) (106, 120) (Mapa.nodo 0 Mapa.hoja (107, 108) Mapa.hoja)) (107, 127) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (109, 129) Mapa.hoja) (110, 111) (Mapa.nodo 0 Mapa.hoja (110, 121) Mapa.hoja))))
          (111, 131)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (112, 113) Mapa.hoja) (112, 132) Mapa.hoja) (114, 133) (Mapa.nodo 0 Mapa.hoja (115, 116) Mapa.hoja)) (115, 123) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (117, 118) Mapa.hoja) (117, 124) Mapa.hoja) (118, 136) (Mapa.nodo 0 Mapa.hoja (119, 126) Mapa.hoja)))
            (120, 127)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (121, 129) Mapa.hoja) (121, 130) Mapa.hoja) (122, 131) (Mapa.nodo 0 Mapa.hoja (122, 132) Mapa.hoja)) (123, 134) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (124, 135) Mapa.hoja) (125, 136) (Mapa.nodo 0 Mapa.hoja (125, 137) Mapa.hoja)))))))
    (126, 143)
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (127, 138) Mapa.hoja) (127, 145) Mapa.hoja) (128, 138) (Mapa.nodo 0 Mapa.hoja (128, 146) Mapa.hoja)) (129, 139) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (130, 148) Mapa.hoja) (132, 140) Mapa.hoja) (133, 141) (Mapa.nodo 0 Mapa.hoja (134, 141) Mapa.hoja)))
            (134, 152)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (135, 154) Mapa.hoja) (137, 156) Mapa.hoja) (139, 147) (Mapa.nodo 0 Mapa.hoja (140, 150) Mapa.hoja)) (141, 163) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (142, 143) Mapa.hoja) (142, 159) (Mapa.nodo 0 Mapa.hoja (143, 169) Mapa.hoja))))
          (144, 145)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (144, 160) Mapa.hoja) (146, 147) Mapa.hoja) (146, 171) (Mapa.nodo 0 Mapa.hoja (148, 173) Mapa.hoja)) (149, 150) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (149, 174) Mapa.hoja) (150, 151) Mapa.hoja) (150, 162) (Mapa.nodo 0 Mapa.hoja (151, 176) Mapa.hoja)))
            (152, 153)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (153, 164) Mapa.hoja) (154, 178) Mapa.hoja) (155, 156) (Mapa.nodo 0 Mapa.hoja (155, 165) Mapa.hoja)) (156, 180) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (157, 158) Mapa.hoja) (157, 166) (Mapa.nodo 0 Mapa.hoja (158, 182) Mapa.hoja)))))
        (159, 168)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (159, 184) Mapa.hoja) (160, 169) Mapa.hoja) (160, 185) (Mapa.nodo 0 Mapa.hoja (161, 173) Mapa.hoja)) (161, 174) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 175) Mapa.hoja) (163, 176) Mapa.hoja) (163, 177) (Mapa.nodo 0 Mapa.hoja (164, 178) Mapa.hoja)))
            (165, 179)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (166, 180) Mapa.hoja) (166, 181) Mapa.hoja) (167, 182) (Mapa.nodo 0 Mapa.hoja (167, 189) Mapa.hoja)) (168, 192) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (170, 185) Mapa.hoja) (170, 195) (Mapa.nodo 0 Mapa.hoja (171, 186) Mapa.hoja))))
          (172, 186)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (172, 197) Mapa.hoja) (173, 187) Mapa.hoja) (175, 200) (Mapa.nodo 0 Mapa.hoja (177, 202) Mapa.hoja)) (178, 188) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (178, 204) Mapa.hoja) (179, 188) Mapa.hoja) (179, 205) (Mapa.nodo 0 Mapa.hoja (181, 207) Mapa.hoja)))
            (183, 189)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 210) Mapa.hoja) (184, 191) Mapa.hoja) (185, 194) (Mapa.nodo 0 Mapa.hoja (186, 196) Mapa.hoja)) (187, 198) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 209) Mapa.hoja) (190, 191) (Mapa.nodo 0 Mapa.hoja (190, 220) Mapa.hoja))))))
      (192, 222)
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (193, 194) Mapa.hoja) (193, 223) Mapa.hoja) (194, 212) (Mapa.nodo 0 Mapa.hoja (195, 196) Mapa.hoja)) (196, 213) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (197, 198) Mapa.hoja) (198, 199) Mapa.hoja) (198, 214) (Mapa.nodo 0 Mapa.hoja (199, 227) Mapa.hoja)))
            (200, 228)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (201, 202) Mapa.hoja) (201, 216) Mapa.hoja) (202, 230) (Mapa.nodo 0 Mapa.hoja (203, 204) Mapa.hoja)) (203, 217) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (205, 232) Mapa.hoja) (206, 207) (Mapa.nodo 0 Mapa.hoja (206, 218) Mapa.hoja))))
          (207, 234)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (208, 209) Mapa.hoja) (208, 235) Mapa.hoja) (210, 236) (Mapa.nodo 0 Mapa.hoja (211, 222) Mapa.hoja)) (211, 223) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (212, 224) Mapa.hoja) (213, 225) Mapa.hoja) (214, 226) (Mapa.nodo 0 Mapa.hoja (215, 227) Mapa.hoja)))
            (215, 228)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (216, 229) Mapa.hoja) (216, 239) Mapa.hoja) (217, 230) (Mapa.nodo 0 Mapa.hoja (217, 240) Mapa.hoja)) (218, 233) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (219, 234) Mapa.hoja) (219, 235) (Mapa.nodo 0 Mapa.hoja (220, 237) Mapa.hoja)))))
        (221, 237)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (221, 244) Mapa.hoja) (222, 238) Mapa.hoja) (222, 246) (Mapa.nodo 0 Mapa.hoja (224, 248) Mapa.hoja)) (225, 250) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (226, 252) Mapa.hoja) (228, 239) Mapa.hoja) (229, 255) (Mapa.nodo 0 Mapa.hoja (231, 240) Mapa.hoja)))
            (231, 258)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (232, 241) Mapa.hoja) (233, 241) Mapa.hoja) (233, 260) (Mapa.nodo 0 Mapa.hoja (235, 242) Mapa.hoja)) (235, 262) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (236, 243) Mapa.hoja) (237, 265) (Mapa.nodo 0 Mapa.hoja (238, 245) Mapa.hoja))))
          (239, 254)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (240, 257) Mapa.hoja) (241, 259) Mapa.hoja) (242, 263) (Mapa.nodo 0 Mapa.hoja (243, 274) Mapa.hoja)) (244, 245) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (245, 266) Mapa.hoja) (246, 247) Mapa.hoja) (247, 267) (Mapa.nodo 0 Mapa.hoja (248, 278) Mapa.hoja)))
            (249, 250)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (249, 268) Mapa.hoja) (250, 279) Mapa.hoja) (251, 252) (Mapa.nodo 0 Mapa.hoja (251, 269) Mapa.hoja)) (252, 281) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (253, 254) Mapa.hoja) (253, 282) (Mapa.nodo 0 Mapa.hoja (255, 284) Mapa.hoja))))))))
  (256, 257)
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (256, 285) Mapa.hoja) (258, 259) Mapa.hoja) (258, 286) (Mapa.nodo 0 Mapa.hoja (260, 287) Mapa.hoja)) (261, 262) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (261, 272) Mapa.hoja) (263, 264) Mapa.hoja) (263, 273) (Mapa.nodo 0 Mapa.hoja (264, 290) Mapa.hoja)))
            (265, 275)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (266, 276) Mapa.hoja) (267, 277) Mapa.hoja) (268, 278) (Mapa.nodo 0 Mapa.hoja (269, 279) Mapa.hoja)) (269, 280) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (270, 281) Mapa.hoja) (270, 282) (Mapa.nodo 0 Mapa.hoja (271, 284) Mapa.hoja))))
          (271, 285)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (272, 288) Mapa.hoja) (273, 289) Mapa.hoja) (274, 290) (Mapa.nodo 0 Mapa.hoja (274, 291) Mapa.hoja)) (275, 298) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (276, 300) Mapa.hoja) (277, 292) Mapa.hoja) (277, 302) (Mapa.nodo 0 Mapa.hoja (278, 292) Mapa.hoja)))
            (278, 303)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (280, 305) Mapa.hoja) (282, 293) Mapa.hoja) (283, 293) (Mapa.nodo 0 Mapa.hoja (283, 308) Mapa.hoja)) (284, 294) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (284, 310) Mapa.hoja) (285, 295) (Mapa.nodo 0 Mapa.hoja (286, 296) Mapa.hoja)))))
        (287, 297)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (288, 297) Mapa.hoja) (288, 315) Mapa.hoja) (289, 317) (Mapa.nodo 0 Mapa.hoja (291, 319) Mapa.hoja)) (293, 307) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (294, 309) Mapa.hoja) (295, 311) Mapa.hoja) (296, 313) (Mapa.nodo 0 Mapa.hoja (297, 325) Mapa.hoja)))
            (298, 328)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (299, 300) Mapa.hoja) (299, 320) Mapa.hoja) (300, 330) (Mapa.nodo 0 Mapa.hoja (301, 302) Mapa.hoja)) (301, 321) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (303, 332) Mapa.hoja) (304, 305) (Mapa.nodo 0 Mapa.hoja (304, 322) Mapa.hoja))))
          (305, 334)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (306, 307) Mapa.hoja) (306, 335) Mapa.hoja) (308, 309) (Mapa.nodo 0 Mapa.hoja (308, 336) Mapa.hoja)) (310, 337) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (311, 312) Mapa.hoja) (312, 339) Mapa.hoja) (313, 314) (Mapa.nodo 0 Mapa.hoja (313, 324) Mapa.hoja)))
            (314, 340)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (315, 316) Mapa.hoja) (316, 326) Mapa.hoja) (317, 342) (Mapa.nodo 0 Mapa.hoja (318, 319) Mapa.hoja)) (318, 327) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (320, 328) Mapa.hoja) (320, 329) (Mapa.nodo 0 Mapa.hoja (321, 330) Mapa.hoja))))))
      (321, 344)
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (322, 333) Mapa.hoja) (323, 334) Mapa.hoja) (323, 335) (Mapa.nodo 0 Mapa.hoja (324, 339) Mapa.hoja)) (325, 340) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (325, 341) Mapa.hoja) (326, 342) Mapa.hoja) (327, 350) (Mapa.nodo 0 Mapa.hoja (328, 343) Mapa.hoja)))
            (329, 353)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (331, 344) Mapa.hoja) (331, 356) Mapa.hoja) (332, 345) (Mapa.nodo 0 Mapa.hoja (333, 345) Mapa.hoja)) (333, 358) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (335, 346) Mapa.hoja) (335, 360) (Mapa.nodo 0 Mapa.hoja (336, 347) Mapa.hoja))))
          (337, 348)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (338, 349) Mapa.hoja) (338, 366) Mapa.hoja) (339, 349) (Mapa.nodo 0 Mapa.hoja (339, 367) Mapa.hoja)) (341, 369) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (342, 350) Mapa.hoja) (342, 371) Mapa.hoja) (343, 352) (Mapa.nodo 0 Mapa.hoja (344, 355) Mapa.hoja)))
            (345, 357)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (346, 361) Mapa.hoja) (347, 363) Mapa.hoja) (348, 365) (Mapa.nodo 0 Mapa.hoja (351, 352) Mapa.hoja)) (351, 379) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (353, 381) Mapa.hoja) (354, 355) (Mapa.nodo 0 Mapa.hoja (354, 382) Mapa.hoja)))))
        (356, 357)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (356, 383) Mapa.hoja) (358, 384) Mapa.hoja) (359, 360) (Mapa.nodo 0 Mapa.hoja (359, 373) Mapa.hoja)) (361, 362) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (361, 374) Mapa.hoja) (362, 387) Mapa.hoja) (363, 364) (Mapa.nodo 0 Mapa.hoja (363, 375) Mapa.hoja)))
            (364, 389)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (365, 366) Mapa.hoja) (365, 376) Mapa.hoja) (367, 391) (Mapa.nodo 0 Mapa.hoja (368, 369) Mapa.hoja)) (368, 377) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (369, 392) Mapa.hoja) (370, 371) (Mapa.nodo 0 Mapa.hoja (370, 378) Mapa.hoja))))
          (372, 381)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (372, 382) Mapa.hoja) (373, 385) Mapa.hoja) (374, 386) (Mapa.nodo 0 Mapa.hoja (375, 387) Mapa.hoja)) (375, 388) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (376, 389) Mapa.hoja) (376, 398) Mapa.hoja) (377, 399) (Mapa.nodo 0 Mapa.hoja (378, 392) Mapa.hoja)))
            (379, 393)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (380, 393) Mapa.hoja) (380, 400) Mapa.hoja) (381, 394) (Mapa.nodo 0 Mapa.hoja (382, 395) Mapa.hoja)) (382, 402) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (383, 396) Mapa.hoja) (384, 397) (Mapa.nodo 0 Mapa.hoja (385, 397) Mapa.hoja)))))))
    (385, 407)
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (386, 409) Mapa.hoja) (388, 411) Mapa.hoja) (390, 398) (Mapa.nodo 0 Mapa.hoja (390, 412) Mapa.hoja)) (391, 399) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (394, 401) Mapa.hoja) (395, 403) Mapa.hoja) (396, 405) (Mapa.nodo 0 Mapa.hoja (397, 415) Mapa.hoja)))
            (399, 413)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (400, 401) Mapa.hoja) (400, 418) Mapa.hoja) (402, 420) (Mapa.nodo 0 Mapa.hoja (403, 404) Mapa.hoja)) (404, 421) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (405, 406) Mapa.hoja) (405, 414) (Mapa.nodo 0 Mapa.hoja (406, 422) Mapa.hoja))))
          (407, 408)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (408, 416) Mapa.hoja) (409, 424) Mapa.hoja) (410, 411) (Mapa.nodo 0 Mapa.hoja (410, 417) Mapa.hoja)) (412, 413) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (414, 421) Mapa.hoja) (415, 422) Mapa.hoja) (415, 423) (Mapa.nodo 0 Mapa.hoja (416, 424) Mapa.hoja)))
            (417, 428)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (418, 425) Mapa.hoja) (419, 425) Mapa.hoja) (419, 429) (Mapa.nodo 0 Mapa.hoja (420, 426) Mapa.hoja)) (421, 427) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (421, 433) Mapa.hoja) (423, 435) (Mapa.nodo 0 Mapa.hoja (424, 428) Mapa.hoja)))))
        (424, 437)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (425, 438) Mapa.hoja) (426, 430) Mapa.hoja) (427, 432) (Mapa.nodo 0 Mapa.hoja (429, 430) Mapa.hoja)) (430, 439) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (431, 432) Mapa.hoja) (431, 443) Mapa.hoja) (433, 445) (Mapa.nodo 0 Mapa.hoja (434, 435) Mapa.hoja)))
            (434, 440)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (435, 446) Mapa.hoja) (436, 437) Mapa.hoja) (436, 441) (Mapa.nodo 0 Mapa.hoja (438, 442) Mapa.hoja)) (439, 443) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (440, 448) Mapa.hoja) (441, 446) (Mapa.nodo 0 Mapa.hoja (442, 452) Mapa.hoja))))
          (443, 447)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (443, 454) Mapa.hoja) (444, 447) Mapa.hoja) (444, 455) (Mapa.nodo 0 Mapa.hoja (445, 448) Mapa.hoja)) (449, 450) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (449, 456) Mapa.hoja) (450, 461) Mapa.hoja) (451, 452) (Mapa.nodo 0 Mapa.hoja (451, 458) Mapa.hoja)))
            (452, 464)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (453, 454) Mapa.hoja) (453, 459) Mapa.hoja) (455, 466) (Mapa.nodo 0 Mapa.hoja (456, 460) Mapa.hoja)) (457, 461) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (457, 462) Mapa.hoja) (458, 463) (Mapa.nodo 0 Mapa.hoja (458, 467) Mapa.hoja))))))
      (459, 464)
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (459, 468) Mapa.hoja) (460, 470) Mapa.hoja) (462, 472) (Mapa.nodo 0 Mapa.hoja (463, 475) Mapa.hoja)) (465, 468) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (465, 478) Mapa.hoja) (466, 469) Mapa.hoja) (467, 474) (Mapa.nodo 0 Mapa.hoja (468, 477) Mapa.hoja)))
            (469, 479)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (470, 483) Mapa.hoja) (471, 472) Mapa.hoja) (471, 480) (Mapa.nodo 0 Mapa.hoja (473, 474) Mapa.hoja)) (473, 484) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (475, 486) Mapa.hoja) (476, 477) (Mapa.nodo 0 Mapa.hoja (476, 487) Mapa.hoja))))
          (477, 482)
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (478, 479) Mapa.hoja) (479, 483) Mapa.hoja) (480, 489) (Mapa.nodo 0 Mapa.hoja (481, 486) Mapa.hoja)) (481, 487) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (482, 488) Mapa.hoja) (483, 489) Mapa.hoja) (484, 490) (Mapa.nodo 0 Mapa.hoja (485, 490) Mapa.hoja)))
            (485, 492)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (486, 491) Mapa.hoja) (486, 494) Mapa.hoja) (488, 496) (Mapa.nodo 0 Mapa.hoja (489, 498) Mapa.hoja)) (490, 499) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (491, 493) Mapa.hoja) (492, 493) (Mapa.nodo 0 Mapa.hoja (493, 500) Mapa.hoja)))))
        (494, 495)
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (495, 501) Mapa.hoja) (496, 507) Mapa.hoja) (497, 498) (Mapa.nodo 0 Mapa.hoja (497, 502) Mapa.hoja)) (498, 508) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (499, 504) Mapa.hoja) (500, 505) Mapa.hoja) (501, 506) (Mapa.nodo 0 Mapa.hoja (502, 507) Mapa.hoja)))
            (503, 508)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (503, 509) Mapa.hoja) (504, 511) Mapa.hoja) (505, 513) (Mapa.nodo 0 Mapa.hoja (506, 510) Mapa.hoja)) (506, 515) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (507, 510) Mapa.hoja) (507, 516) (Mapa.nodo 0 Mapa.hoja (509, 518) Mapa.hoja))))
          (511, 522)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (512, 513) Mapa.hoja) (512, 519) Mapa.hoja) (513, 523) (Mapa.nodo 0 Mapa.hoja (514, 515) Mapa.hoja)) (514, 520) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (516, 525) Mapa.hoja) (517, 518) (Mapa.nodo 0 Mapa.hoja (517, 521) Mapa.hoja)))
            (519, 522)
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (520, 523) Mapa.hoja) (520, 526) Mapa.hoja) (521, 527) (Mapa.nodo 0 Mapa.hoja (524, 526) Mapa.hoja)) (524, 528) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (525, 527) Mapa.hoja) (527, 529) (Mapa.nodo 0 Mapa.hoja (528, 529) Mapa.hoja)))))))))

/-- Las 77 caras: listas ciclicas de indices de arista (subdivididas). -/
def caras : List (List Nat) := [
  [46, 36, 31, 26, 25, 15, 13, 14, 23, 30, 45, 56, 57, 47],
  [133, 122, 113, 102, 101, 90, 88, 89, 100, 112, 132, 145, 146, 134],
  [91, 113, 114, 103, 93, 92, 74, 60, 59, 50, 48, 49, 58, 73],
  [88, 80, 72, 56, 57, 47, 46, 49, 58, 73, 91, 102, 101, 90],
  [71, 70, 79, 99, 111, 129, 143, 131, 130, 112, 100, 89, 87],
  [30, 23, 24, 35, 43, 44, 69, 70, 71, 87, 80, 72, 45],
  [68, 55, 54, 66, 77, 82, 83, 106, 107, 108, 125, 120, 109, 84],
  [111, 99, 98, 110, 121, 127, 128, 152, 154, 155, 172, 164, 156, 129],
  [86, 98, 79, 69, 44, 29, 28, 34, 41, 42, 67, 78, 85],
  [128, 142, 126, 120, 109, 84, 68, 67, 78, 85, 86, 110, 121, 127],
  [170, 171, 192, 205, 206, 231, 222, 207, 173, 155, 154, 152, 153],
  [108, 107, 119, 141, 151, 169, 191, 171, 170, 153, 142, 126, 125],
  [268, 267, 283, 290, 314, 328, 354, 378, 356, 355, 330, 315, 292, 291],
  [206, 205, 221, 230, 252, 269, 293, 316, 295, 294, 270, 253, 232, 231],
  [228, 221, 192, 191, 169, 167, 168, 189, 204, 227, 250, 251, 229],
  [293, 331, 329, 315, 292, 291, 268, 250, 251, 229, 228, 230, 252, 269],
  [266, 265, 282, 313, 327, 351, 376, 353, 352, 328, 314, 290, 289],
  [204, 189, 190, 220, 225, 226, 264, 265, 266, 289, 283, 267, 227],
  [16, 9, 5, 4, 2, 0, 1, 3, 6, 15, 25, 26, 17],
  [50, 59, 52, 37, 32, 18, 8, 7, 9, 16, 17, 31, 36, 48],
  [27, 19, 20, 33, 38, 39, 63, 64, 65, 82, 77, 66, 40],
  [41, 34, 22, 21, 12, 10, 11, 19, 27, 40, 54, 55, 42],
  [209, 208, 222, 232, 253, 270, 296, 317, 298, 297, 271, 254, 235, 233],
  [157, 144, 143, 156, 164, 172, 173, 207, 208, 209, 233, 223, 210, 174],
  [175, 165, 158, 146, 145, 132, 130, 131, 144, 157, 174, 193, 194, 176],
  [300, 284, 272, 256, 255, 236, 234, 235, 254, 271, 299, 319, 320, 301],
  [237, 272, 258, 239, 238, 212, 197, 196, 179, 177, 178, 195, 211],
  [234, 223, 210, 193, 194, 176, 175, 178, 195, 211, 237, 256, 255, 236],
  [273, 257, 258, 284, 300, 301, 334, 335, 336, 363, 347, 337, 302],
  [303, 285, 260, 259, 240, 238, 239, 257, 273, 302, 321, 322, 304],
  [367, 383, 369, 349, 340, 306, 275, 274, 285, 303, 304, 339, 348, 366],
  [427, 442, 429, 411, 398, 365, 338, 337, 347, 363, 364, 397, 410, 425],
  [428, 429, 443, 458, 459, 479, 465, 460, 430, 402, 401, 399, 400],
  [338, 321, 322, 339, 348, 366, 367, 401, 399, 400, 428, 411, 398, 365],
  [370, 384, 350, 341, 307, 278, 277, 286, 305, 306, 340, 349, 368],
  [430, 460, 444, 432, 431, 403, 385, 384, 370, 368, 369, 383, 402],
  [373, 404, 387, 375, 374, 345, 326, 325, 312, 310, 311, 324, 344],
  [307, 341, 342, 323, 309, 308, 280, 263, 262, 246, 244, 245, 261, 278],
  [343, 342, 350, 385, 403, 433, 445, 435, 434, 405, 386, 372, 371],
  [280, 279, 287, 311, 324, 344, 373, 386, 372, 371, 343, 323, 309, 308],
  [247, 224, 203, 202, 188, 186, 187, 201, 217, 246, 262, 263, 248],
  [312, 325, 288, 281, 249, 219, 218, 224, 247, 248, 279, 287, 310],
  [243, 276, 277, 261, 245, 244, 217, 201, 200, 185, 183, 184, 199, 216],
  [241, 242, 260, 274, 275, 305, 286, 276, 243, 216, 215, 213, 214],
  [182, 213, 215, 199, 184, 183, 163, 150, 149, 140, 138, 139, 148, 162],
  [135, 159, 160, 147, 137, 136, 117, 105, 104, 94, 92, 93, 103, 115],
  [161, 160, 166, 197, 212, 240, 259, 242, 241, 214, 198, 181, 180],
  [117, 116, 123, 139, 148, 162, 182, 198, 181, 180, 161, 147, 137, 136],
  [361, 346, 334, 320, 319, 299, 297, 298, 318, 333, 360, 381, 382, 362],
  [424, 440, 426, 410, 397, 364, 336, 335, 346, 361, 362, 395, 409, 422],
  [476, 492, 484, 478, 477, 457, 441, 440, 424, 422, 423, 439, 456],
  [419, 453, 454, 438, 421, 420, 396, 382, 381, 360, 358, 359, 380, 394],
  [455, 454, 464, 482, 491, 504, 510, 506, 505, 493, 483, 475, 474],
  [396, 395, 409, 423, 439, 456, 476, 483, 475, 474, 455, 438, 421, 420],
  [473, 481, 464, 453, 419, 394, 393, 408, 417, 418, 452, 463, 471],
  [501, 516, 509, 503, 502, 491, 482, 481, 473, 471, 472, 480, 490],
  [451, 437, 436, 449, 461, 466, 467, 485, 486, 487, 497, 495, 488, 468],
  [542, 557, 553, 544, 543, 534, 528, 527, 519, 517, 518, 526, 533],
  [470, 480, 472, 463, 452, 418, 391, 390, 407, 415, 416, 450, 462, 469],
  [500, 508, 498, 495, 488, 468, 451, 450, 462, 469, 470, 489, 496, 499],
  [389, 377, 376, 388, 406, 412, 413, 446, 447, 448, 466, 461, 449, 414],
  [415, 407, 379, 378, 354, 352, 353, 377, 389, 414, 436, 437, 416],
  [523, 524, 532, 536, 537, 551, 541, 538, 525, 515, 514, 512, 513],
  [487, 486, 494, 507, 511, 522, 531, 524, 523, 513, 508, 498, 497],
  [562, 561, 566, 568, 576, 582, 591, 598, 593, 592, 584, 577, 570, 569],
  [537, 536, 540, 550, 556, 563, 571, 578, 573, 572, 564, 557, 552, 551],
  [548, 540, 532, 531, 522, 520, 521, 529, 535, 547, 554, 555, 549],
  [571, 585, 583, 577, 570, 569, 562, 554, 555, 549, 548, 550, 556, 563],
  [560, 559, 565, 575, 581, 588, 597, 590, 589, 582, 576, 568, 567],
  [535, 529, 530, 539, 545, 546, 558, 559, 560, 567, 566, 561, 547],
  [594, 603, 600, 596, 595, 587, 580, 579, 574, 572, 573, 578, 586],
  [592, 593, 599, 601, 602, 605, 604, 603, 594, 586, 585, 583, 584],
  [95, 81, 62, 61, 53, 51, 52, 60, 74, 94, 104, 105, 96],
  [140, 149, 124, 118, 97, 76, 75, 81, 95, 96, 116, 123, 138],
  [179, 196, 166, 159, 135, 115, 114, 122, 133, 134, 158, 165, 177],
  [357, 392, 393, 380, 359, 358, 333, 318, 317, 296, 294, 295, 316, 332],
  [355, 356, 379, 390, 391, 417, 408, 392, 357, 332, 331, 329, 330]]

/-- Tabla de ceros de tamanio `E`: semilla del recuento y del marcado. -/
def cerosMapa : Mapa Nat := (Mapa.nodo 303
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))))
    0
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))))
  0
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))))
    0
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))))))

/-- Cuantas caras usan cada arista (tabla literal, la produce el generador). -/
def incidenciasMapa : Mapa Nat := (Mapa.nodo 303
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          1
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))))
        1
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))))
      1
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))))
        2
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))))
    1
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))
        2
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))))
      2
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))
        2
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))))))
  2
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))))
        2
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))))
      2
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))))
        2
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))))))
    2
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))
        1
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))
          1
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))))
      2
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja))))
          2
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            2
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))))
        2
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))
          1
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))))))

/-- Marca de frontera: 1 en cada arista recorrida por los ciclos. -/
def marcaMapa : Mapa Nat := (Mapa.nodo 303
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          1
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        1
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))
      1
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))))
    1
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))))
  0
  (Mapa.nodo 151
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))))
    0
    (Mapa.nodo 75
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))
        1
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))
          1
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))))
      0
      (Mapa.nodo 37
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja))))
          0
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            0
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))))
        0
        (Mapa.nodo 18
          (Mapa.nodo 9
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja))))
          1
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))
            1
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)))))))))

/-- Fila del arbol BFS de cada vertice: `(padre, nivel, arista testigo)`. -/
def padreMapa : Mapa (Nat × Nat × Nat) := (Mapa.nodo 265
  (Mapa.nodo 132
    (Mapa.nodo 66
      (Mapa.nodo 33
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (0, 0, 0) Mapa.hoja) (0, 1, 0) Mapa.hoja) (0, 1, 1) (Mapa.nodo 0 Mapa.hoja (5, 3, 4) Mapa.hoja)) (2, 2, 3) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (1, 2, 2) Mapa.hoja) (7, 5, 7) (Mapa.nodo 0 Mapa.hoja (3, 4, 5) Mapa.hoja)))
            (9, 14, 10)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (20, 13, 12) Mapa.hoja) (11, 4, 13) (Mapa.nodo 0 Mapa.hoja (4, 3, 6) Mapa.hoja)) (13, 6, 16) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (7, 5, 9) Mapa.hoja) (6, 6, 8) (Mapa.nodo 0 Mapa.hoja (8, 15, 11) Mapa.hoja))))
          (27, 11, 22)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (10, 5, 14) Mapa.hoja) (23, 5, 25) Mapa.hoja) (15, 16, 19) (Mapa.nodo 0 Mapa.hoja (16, 12, 21) Mapa.hoja)) (36, 9, 29) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (17, 6, 23) Mapa.hoja) (11, 4, 15) (Mapa.nodo 0 Mapa.hoja (18, 6, 26) Mapa.hoja)))
            (14, 7, 18)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 16, 20) Mapa.hoja) (21, 10, 28) (Mapa.nodo 0 Mapa.hoja (17, 6, 24) Mapa.hoja)) (24, 7, 31) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (25, 8, 32) Mapa.hoja) (32, 18, 38) (Mapa.nodo 0 Mapa.hoja (26, 17, 33) Mapa.hoja)))))
        (51, 16, 40)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (35, 12, 41) Mapa.hoja) (27, 11, 34) Mapa.hoja) (37, 8, 43) (Mapa.nodo 0 Mapa.hoja (28, 7, 35) Mapa.hoja)) (22, 7, 30) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (40, 9, 46) Mapa.hoja) (29, 8, 36) (Mapa.nodo 0 Mapa.hoja (40, 9, 48) Mapa.hoja)))
            (30, 9, 37)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 10, 51) Mapa.hoja) (52, 14, 55) (Mapa.nodo 0 Mapa.hoja (55, 9, 56) Mapa.hoja)) (40, 9, 49) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 10, 52) Mapa.hoja) (60, 12, 61) (Mapa.nodo 0 Mapa.hoja (31, 19, 39) Mapa.hoja))))
          (68, 19, 65)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (44, 15, 54) Mapa.hoja) (34, 13, 42) (Mapa.nodo 0 Mapa.hoja (36, 9, 44) Mapa.hoja)) (65, 11, 70) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (38, 8, 45) Mapa.hoja) (45, 10, 57) (Mapa.nodo 0 Mapa.hoja (46, 10, 58) Mapa.hoja)))
            (41, 10, 50)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (47, 11, 60) Mapa.hoja) (43, 11, 53) (Mapa.nodo 0 Mapa.hoja (67, 14, 75) Mapa.hoja)) (49, 20, 63) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 16, 66) Mapa.hoja) (52, 14, 67) (Mapa.nodo 0 Mapa.hoja (53, 10, 69) Mapa.hoja))))))
      (55, 9, 72)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 13, 62) Mapa.hoja) (69, 18, 82) Mapa.hoja) (63, 17, 77) (Mapa.nodo 0 Mapa.hoja (52, 14, 68) Mapa.hoja)) (72, 14, 85) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (90, 13, 86) Mapa.hoja) (74, 11, 87) (Mapa.nodo 0 Mapa.hoja (66, 10, 80) Mapa.hoja)))
            (74, 11, 88)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 11, 73) Mapa.hoja) (78, 13, 92) (Mapa.nodo 0 Mapa.hoja (59, 12, 74) Mapa.hoja)) (80, 15, 95) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (67, 14, 81) Mapa.hoja) (61, 15, 76) (Mapa.nodo 0 Mapa.hoja (65, 11, 79) Mapa.hoja))))
          (74, 11, 89)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (93, 13, 101) Mapa.hoja) (77, 14, 93) (Mapa.nodo 0 Mapa.hoja (96, 14, 104) Mapa.hoja)) (68, 19, 83) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (105, 19, 108) Mapa.hoja) (70, 15, 84) (Mapa.nodo 0 Mapa.hoja (82, 12, 98) Mapa.hoja)))
            (82, 12, 99)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (83, 12, 100) Mapa.hoja) (75, 12, 90) (Mapa.nodo 0 Mapa.hoja (76, 12, 91) Mapa.hoja)) (102, 14, 114) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (78, 13, 94) Mapa.hoja) (86, 15, 105) (Mapa.nodo 0 Mapa.hoja (81, 16, 97) Mapa.hoja)))))
        (87, 20, 106)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (89, 16, 109) Mapa.hoja) (90, 13, 110) Mapa.hoja) (94, 13, 113) (Mapa.nodo 0 Mapa.hoja (97, 16, 116) Mapa.hoja)) (98, 17, 118) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (106, 18, 125) Mapa.hoja) (100, 17, 120) (Mapa.nodo 0 Mapa.hoja (108, 15, 127) Mapa.hoja)))
            (101, 14, 121)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (91, 13, 111) Mapa.hoja) (111, 14, 130) (Mapa.nodo 0 Mapa.hoja (92, 13, 112) Mapa.hoja)) (113, 15, 133) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (102, 14, 122) Mapa.hoja) (95, 15, 115) (Mapa.nodo 0 Mapa.hoja (116, 17, 136) Mapa.hoja))))
          (97, 16, 117)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (103, 17, 123) Mapa.hoja) (117, 18, 138) (Mapa.nodo 0 Mapa.hoja (99, 21, 119) Mapa.hoja)) (127, 17, 142) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (110, 15, 131) Mapa.hoja) (131, 15, 145) (Mapa.nodo 0 Mapa.hoja (115, 18, 137) Mapa.hoja)))
            (117, 18, 139)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (104, 18, 124) Mapa.hoja) (119, 22, 141) (Mapa.nodo 0 Mapa.hoja (107, 16, 128) Mapa.hoja)) (138, 18, 154) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (109, 14, 129) Mapa.hoja) (121, 16, 144) (Mapa.nodo 0 Mapa.hoja (111, 14, 132) Mapa.hoja)))))))
    (122, 16, 146)
    (Mapa.nodo 66
      (Mapa.nodo 33
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (114, 16, 135) Mapa.hoja) (141, 18, 160) Mapa.hoja) (124, 19, 148) (Mapa.nodo 0 Mapa.hoja (125, 19, 149) Mapa.hoja)) (125, 19, 150) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (127, 17, 152) Mapa.hoja) (129, 15, 156) (Mapa.nodo 0 Mapa.hoja (132, 17, 158) Mapa.hoja)))
            (133, 17, 159)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (143, 22, 167) Mapa.hoja) (169, 21, 169) (Mapa.nodo 0 Mapa.hoja (145, 18, 170) Mapa.hoja)) (127, 17, 153) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (147, 17, 172) Mapa.hoja) (139, 16, 164) (Mapa.nodo 0 Mapa.hoja (130, 17, 157) Mapa.hoja))))
          (150, 19, 175)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (140, 18, 165) Mapa.hoja) (150, 19, 177) Mapa.hoja) (134, 19, 161) (Mapa.nodo 0 Mapa.hoja (152, 20, 180) Mapa.hoja)) (135, 20, 162) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 21, 183) Mapa.hoja) (137, 20, 163) (Mapa.nodo 0 Mapa.hoja (166, 23, 187) Mapa.hoja)))
            (157, 24, 186)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (142, 23, 168) Mapa.hoja) (144, 19, 171) (Mapa.nodo 0 Mapa.hoja (173, 19, 193) Mapa.hoja)) (150, 19, 178) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (141, 18, 166) Mapa.hoja) (153, 21, 181) (Mapa.nodo 0 Mapa.hoja (155, 22, 184) Mapa.hoja)))))
        (180, 22, 200)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (182, 26, 202) Mapa.hoja) (159, 24, 189) Mapa.hoja) (160, 20, 191) (Mapa.nodo 0 Mapa.hoja (185, 21, 205) Mapa.hoja)) (146, 18, 173) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 20, 208) Mapa.hoja) (148, 18, 174) (Mapa.nodo 0 Mapa.hoja (161, 20, 194) Mapa.hoja)))
            (162, 20, 195)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (163, 19, 196) Mapa.hoja) (163, 19, 197) (Mapa.nodo 0 Mapa.hoja (154, 21, 182) Mapa.hoja)) (165, 23, 199) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 21, 185) Mapa.hoja) (166, 23, 201) (Mapa.nodo 0 Mapa.hoja (158, 25, 188) Mapa.hoja))))
          (189, 28, 218)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (159, 24, 190) Mapa.hoja) (160, 20, 192) (Mapa.nodo 0 Mapa.hoja (171, 19, 207) Mapa.hoja)) (173, 19, 210) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (178, 22, 213) Mapa.hoja) (167, 27, 203) (Mapa.nodo 0 Mapa.hoja (191, 26, 225) Mapa.hoja)))
            (184, 25, 220)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (168, 25, 204) Mapa.hoja) (194, 22, 228) (Mapa.nodo 0 Mapa.hoja (185, 21, 221) Mapa.hoja)) (196, 21, 231) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 20, 222) Mapa.hoja) (198, 21, 233) (Mapa.nodo 0 Mapa.hoja (187, 20, 223) Mapa.hoja))))))
      (198, 21, 234)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (175, 21, 211) Mapa.hoja) (202, 21, 238) Mapa.hoja) (177, 20, 212) (Mapa.nodo 0 Mapa.hoja (204, 23, 241) Mapa.hoja)) (178, 22, 214) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (179, 24, 216) Mapa.hoja) (207, 25, 244) (Mapa.nodo 0 Mapa.hoja (181, 24, 217) Mapa.hoja)))
            (235, 28, 248)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 28, 224) Mapa.hoja) (183, 29, 219) (Mapa.nodo 0 Mapa.hoja (223, 24, 251) Mapa.hoja)) (194, 22, 230) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (196, 21, 232) Mapa.hoja) (198, 21, 235) (Mapa.nodo 0 Mapa.hoja (227, 23, 255) Mapa.hoja))))
          (201, 22, 239)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (230, 22, 259) Mapa.hoja) (206, 26, 245) (Mapa.nodo 0 Mapa.hoja (234, 26, 262) Mapa.hoja)) (190, 27, 226) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (237, 29, 265) Mapa.hoja) (211, 25, 250) (Mapa.nodo 0 Mapa.hoja (193, 23, 229) Mapa.hoja)))
            (212, 23, 252)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (213, 22, 253) Mapa.hoja) (214, 22, 254) (Mapa.nodo 0 Mapa.hoja (199, 22, 236) Mapa.hoja)) (200, 22, 237) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (216, 23, 257) Mapa.hoja) (202, 21, 240) (Mapa.nodo 0 Mapa.hoja (240, 24, 274) Mapa.hoja)))))
        (205, 25, 243)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (241, 27, 277) Mapa.hoja) (207, 25, 246) Mapa.hoja) (219, 27, 263) (Mapa.nodo 0 Mapa.hoja (210, 30, 249) Mapa.hoja)) (220, 28, 264) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (222, 26, 267) Mapa.hoja) (228, 23, 272) (Mapa.nodo 0 Mapa.hoja (217, 23, 260) Mapa.hoja)))
            (232, 26, 276)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (235, 28, 279) Mapa.hoja) (236, 31, 281) (Mapa.nodo 0 Mapa.hoja (245, 28, 289) Mapa.hoja)) (238, 27, 283) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (222, 26, 268) Mapa.hoja) (246, 27, 291) (Mapa.nodo 0 Mapa.hoja (224, 24, 269) Mapa.hoja))))
          (250, 24, 294)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (225, 23, 270) Mapa.hoja) (252, 24, 297) (Mapa.nodo 0 Mapa.hoja (226, 23, 271) Mapa.hoja)) (254, 25, 300) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (239, 24, 284) Mapa.hoja) (229, 24, 273) (Mapa.nodo 0 Mapa.hoja (257, 25, 303) Mapa.hoja)))
            (240, 24, 285)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (231, 25, 275) Mapa.hoja) (258, 26, 305) (Mapa.nodo 0 Mapa.hoja (233, 28, 278) Mapa.hoja)) (262, 29, 308) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (235, 28, 280) Mapa.hoja) (242, 29, 287) (Mapa.nodo 0 Mapa.hoja (263, 30, 310) Mapa.hoja))))))))
  (237, 29, 282)
  (Mapa.nodo 132
    (Mapa.nodo 66
      (Mapa.nodo 33
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (245, 28, 290) Mapa.hoja) (247, 28, 292) Mapa.hoja) (249, 25, 295) (Mapa.nodo 0 Mapa.hoja (251, 25, 298) Mapa.hoja)) (281, 25, 319) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (284, 26, 321) Mapa.hoja) (261, 30, 309) (Mapa.nodo 0 Mapa.hoja (263, 30, 311) Mapa.hoja)))
            (243, 32, 288)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (265, 30, 313) Mapa.hoja) (266, 29, 314) (Mapa.nodo 0 Mapa.hoja (292, 27, 329) Mapa.hoja)) (248, 25, 293) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (250, 24, 296) Mapa.hoja) (269, 26, 318) (Mapa.nodo 0 Mapa.hoja (252, 24, 299) Mapa.hoja))))
          (270, 26, 320)
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (293, 28, 335) Mapa.hoja) (255, 25, 302) Mapa.hoja) (256, 26, 304) (Mapa.nodo 0 Mapa.hoja (258, 26, 306) Mapa.hoja)) (260, 29, 307) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (297, 31, 342) Mapa.hoja) (273, 31, 324) (Mapa.nodo 0 Mapa.hoja (264, 31, 312) Mapa.hoja)))
            (274, 33, 326)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (278, 26, 331) Mapa.hoja) (282, 27, 334) (Mapa.nodo 0 Mapa.hoja (284, 26, 337) Mapa.hoja)) (285, 27, 339) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (286, 27, 340) Mapa.hoja) (287, 30, 341) (Mapa.nodo 0 Mapa.hoja (275, 31, 327) Mapa.hoja)))))
        (300, 31, 352)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (276, 30, 328) Mapa.hoja) (302, 29, 355) Mapa.hoja) (277, 28, 330) (Mapa.nodo 0 Mapa.hoja (278, 26, 332) Mapa.hoja)) (305, 28, 358) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (280, 27, 333) Mapa.hoja) (307, 29, 361) (Mapa.nodo 0 Mapa.hoja (293, 28, 346) Mapa.hoja)))
            (309, 28, 363)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (294, 27, 347) Mapa.hoja) (284, 26, 338) (Mapa.nodo 0 Mapa.hoja (295, 28, 348) Mapa.hoja)) (311, 29, 366) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (296, 28, 349) Mapa.hoja) (313, 29, 368) (Mapa.nodo 0 Mapa.hoja (288, 32, 343) Mapa.hoja))))
          (315, 33, 371)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (289, 32, 344) Mapa.hoja) (319, 35, 374) (Mapa.nodo 0 Mapa.hoja (291, 34, 345) Mapa.hoja)) (299, 32, 353) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (301, 30, 356) Mapa.hoja) (304, 29, 359) (Mapa.nodo 0 Mapa.hoja (334, 29, 381) Mapa.hoja)))
            (313, 29, 369)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (297, 31, 350) Mapa.hoja) (316, 34, 372) (Mapa.nodo 0 Mapa.hoja (350, 35, 387) Mapa.hoja)) (298, 32, 351) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (320, 33, 377) Mapa.hoja) (300, 31, 354) (Mapa.nodo 0 Mapa.hoja (356, 31, 391) Mapa.hoja))))))
      (303, 27, 357)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (345, 29, 393) Mapa.hoja) (305, 28, 360) Mapa.hoja) (323, 30, 382) (Mapa.nodo 0 Mapa.hoja (308, 29, 364) Mapa.hoja)) (310, 27, 365) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (366, 31, 400) Mapa.hoja) (324, 30, 383) (Mapa.nodo 0 Mapa.hoja (314, 30, 370) Mapa.hoja)))
            (325, 32, 385)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (317, 33, 373) Mapa.hoja) (328, 33, 388) (Mapa.nodo 0 Mapa.hoja (321, 31, 379) Mapa.hoja)) (332, 28, 392) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (335, 31, 395) Mapa.hoja) (336, 30, 397) (Mapa.nodo 0 Mapa.hoja (337, 28, 398) Mapa.hoja))))
          (339, 31, 401)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (342, 34, 404) Mapa.hoja) (352, 35, 412) (Mapa.nodo 0 Mapa.hoja (343, 34, 406) Mapa.hoja)) (329, 34, 389) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (355, 33, 415) Mapa.hoja) (344, 32, 407) (Mapa.nodo 0 Mapa.hoja (357, 30, 417) Mapa.hoja)))
            (345, 29, 408)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (333, 30, 394) Mapa.hoja) (360, 32, 420) (Mapa.nodo 0 Mapa.hoja (335, 31, 396) Mapa.hoja)) (346, 32, 409) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (361, 33, 422) Mapa.hoja) (347, 31, 410) (Mapa.nodo 0 Mapa.hoja (363, 32, 425) Mapa.hoja)))))
        (348, 29, 411)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (365, 30, 428) Mapa.hoja) (339, 31, 402) Mapa.hoja) (369, 34, 431) (Mapa.nodo 0 Mapa.hoja (341, 33, 403) Mapa.hoja)) (371, 35, 434) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (342, 34, 405) Mapa.hoja) (382, 35, 437) (Mapa.nodo 0 Mapa.hoja (359, 33, 421) Mapa.hoja)))
            (361, 33, 423)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (363, 32, 426) Mapa.hoja) (365, 30, 429) (Mapa.nodo 0 Mapa.hoja (399, 34, 444) Mapa.hoja)) (392, 35, 445) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (351, 36, 413) Mapa.hoja) (393, 38, 447) (Mapa.nodo 0 Mapa.hoja (353, 35, 414) Mapa.hoja))))
          (354, 34, 416)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (356, 31, 418) Mapa.hoja) (358, 31, 419) (Mapa.nodo 0 Mapa.hoja (397, 33, 454) Mapa.hoja)) (374, 34, 439) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (375, 33, 440) Mapa.hoja) (375, 33, 441) (Mapa.nodo 0 Mapa.hoja (376, 31, 442) Mapa.hoja)))
            (398, 32, 458)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (367, 32, 430) Mapa.hoja) (369, 34, 433) (Mapa.nodo 0 Mapa.hoja (379, 37, 446) Mapa.hoja)) (381, 36, 449) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (382, 35, 450) Mapa.hoja) (383, 32, 452) (Mapa.nodo 0 Mapa.hoja (384, 32, 453) Mapa.hoja)))))))
    (376, 31, 443)
    (Mapa.nodo 65
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (391, 33, 460) Mapa.hoja) (401, 38, 466) Mapa.hoja) (394, 37, 461) (Mapa.nodo 0 Mapa.hoja (382, 35, 451) Mapa.hoja)) (395, 36, 462) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (421, 36, 470) Mapa.hoja) (396, 33, 463) (Mapa.nodo 0 Mapa.hoja (405, 34, 471) Mapa.hoja)))
            (385, 34, 455)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (407, 35, 474) Mapa.hoja) (386, 35, 456) (Mapa.nodo 0 Mapa.hoja (411, 35, 477) Mapa.hoja)) (388, 34, 457) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (390, 33, 459) Mapa.hoja) (412, 34, 479) (Mapa.nodo 0 Mapa.hoja (405, 34, 472) Mapa.hoja))))
          (397, 33, 464)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (408, 36, 475) Mapa.hoja) (410, 36, 478) (Mapa.nodo 0 Mapa.hoja (400, 39, 467) Mapa.hoja)) (429, 40, 487) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (402, 36, 468) Mapa.hoja) (414, 35, 480) (Mapa.nodo 0 Mapa.hoja (415, 34, 481) Mapa.hoja)))
            (415, 34, 482)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (409, 36, 476) Mapa.hoja) (418, 40, 485) (Mapa.nodo 0 Mapa.hoja (420, 37, 488) Mapa.hoja)) (421, 36, 489) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (424, 37, 492) Mapa.hoja) (430, 39, 497) (Mapa.nodo 0 Mapa.hoja (426, 38, 495) Mapa.hoja)))))
        (432, 38, 499)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (427, 37, 496) Mapa.hoja) (421, 36, 490) Mapa.hoja) (435, 36, 502) (Mapa.nodo 0 Mapa.hoja (423, 35, 491) Mapa.hoja)) (437, 38, 505) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (424, 37, 493) Mapa.hoja) (425, 41, 494) (Mapa.nodo 0 Mapa.hoja (430, 39, 498) Mapa.hoja)))
            (434, 37, 503)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (446, 37, 510) Mapa.hoja) (438, 42, 507) (Mapa.nodo 0 Mapa.hoja (431, 39, 500) Mapa.hoja)) (447, 41, 514) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (433, 37, 501) Mapa.hoja) (435, 36, 504) (Mapa.nodo 0 Mapa.hoja (443, 40, 512) Mapa.hoja))))
          (440, 38, 509)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (456, 50, 518) Mapa.hoja) (449, 51, 517) (Mapa.nodo 0 Mapa.hoja (452, 44, 520) Mapa.hoja)) (442, 43, 511) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (454, 41, 523) Mapa.hoja) (443, 40, 513) (Mapa.nodo 0 Mapa.hoja (444, 42, 515) Mapa.hoja)))
            (460, 49, 526)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (462, 52, 528) Mapa.hoja) (451, 45, 521) (Mapa.nodo 0 Mapa.hoja (453, 42, 524) Mapa.hoja)) (470, 48, 533) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (450, 52, 519) Mapa.hoja) (472, 51, 534) (Mapa.nodo 0 Mapa.hoja (458, 46, 529) Mapa.hoja))))))
      (459, 43, 531)
      (Mapa.nodo 32
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (468, 44, 536) Mapa.hoja) (455, 43, 525) Mapa.hoja) (458, 46, 530) (Mapa.nodo 0 Mapa.hoja (459, 43, 532) Mapa.hoja)) (466, 44, 538) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (483, 47, 542) Mapa.hoja) (480, 49, 544) (Mapa.nodo 0 Mapa.hoja (471, 50, 543) Mapa.hoja)))
            (474, 48, 545)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (467, 47, 539) Mapa.hoja) (463, 47, 535) (Mapa.nodo 0 Mapa.hoja (477, 45, 548) Mapa.hoja)) (468, 44, 540) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (465, 45, 537) Mapa.hoja) (469, 45, 541) (Mapa.nodo 0 Mapa.hoja (489, 48, 553) Mapa.hoja))))
          (487, 47, 555)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (477, 45, 550) Mapa.hoja) (479, 46, 552) (Mapa.nodo 0 Mapa.hoja (473, 49, 546) Mapa.hoja)) (490, 51, 559) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (475, 48, 547) Mapa.hoja) (476, 46, 549) (Mapa.nodo 0 Mapa.hoja (482, 46, 556) Mapa.hoja)))
            (483, 47, 557)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (484, 50, 558) Mapa.hoja) (486, 49, 561) (Mapa.nodo 0 Mapa.hoja (493, 51, 567) Mapa.hoja)) (491, 50, 566) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (486, 49, 562) Mapa.hoja) (494, 50, 569) (Mapa.nodo 0 Mapa.hoja (488, 47, 563) Mapa.hoja)))))
        (498, 49, 572)
        (Mapa.nodo 16
          (Mapa.nodo 8
            (Mapa.nodo 4 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (489, 48, 564) Mapa.hoja) (490, 51, 565) Mapa.hoja) (493, 51, 568) (Mapa.nodo 0 Mapa.hoja (495, 51, 570) Mapa.hoja)) (507, 49, 578) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (508, 50, 579) Mapa.hoja) (499, 52, 575) (Mapa.nodo 0 Mapa.hoja (500, 52, 576) Mapa.hoja)))
            (510, 50, 583)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (496, 48, 571) Mapa.hoja) (498, 49, 574) (Mapa.nodo 0 Mapa.hoja (503, 51, 580) Mapa.hoja)) (507, 49, 585) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (504, 53, 581) Mapa.hoja) (513, 54, 589) (Mapa.nodo 0 Mapa.hoja (505, 53, 582) Mapa.hoja))))
          (515, 52, 592)
          (Mapa.nodo 7
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (506, 51, 584) Mapa.hoja) (507, 49, 586) (Mapa.nodo 0 Mapa.hoja (518, 53, 595) Mapa.hoja)) (509, 52, 587) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (512, 55, 590) Mapa.hoja) (514, 53, 593) (Mapa.nodo 0 Mapa.hoja (527, 52, 600) Mapa.hoja)))
            (511, 54, 588)
            (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (513, 54, 591) Mapa.hoja) (528, 54, 602) (Mapa.nodo 0 Mapa.hoja (516, 50, 594) Mapa.hoja)) (520, 54, 599) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (525, 51, 603) Mapa.hoja) (529, 53, 605) (Mapa.nodo 0 Mapa.hoja (527, 52, 604) Mapa.hoja)))))))))

/-- Primer ciclo de frontera: vertices orientados y aristas. -/
def ciclo1V : List Nat := [
  0,
  1,
  5,
  3,
  7,
  6,
  14,
  25,
  30,
  42,
  43,
  60,
  48,
  67,
  61,
  81,
  98,
  104,
  125,
  137,
  156,
  180,
  166,
  157,
  158,
  182,
  167,
  189,
  183,
  210,
  236,
  243,
  274,
  291,
  319,
  318,
  327,
  350,
  342,
  371,
  370,
  378,
  392,
  369,
  368,
  377,
  399,
  413,
  412,
  390,
  398,
  376,
  389,
  364,
  363,
  375,
  388,
  411,
  410,
  417,
  428,
  424,
  437,
  436,
  441,
  446,
  435,
  434,
  440,
  448,
  445,
  433,
  421,
  427,
  432,
  431,
  443,
  447,
  444,
  455,
  466,
  469,
  479,
  483,
  470,
  460,
  456,
  449,
  450,
  461,
  457,
  462,
  472,
  471,
  480,
  489,
  498,
  508,
  503,
  509,
  518,
  517,
  521,
  527,
  529,
  528,
  524,
  526,
  520,
  523,
  513,
  512,
  519,
  522,
  511,
  504,
  499,
  490,
  484,
  473,
  474,
  467,
  458,
  451,
  452,
  442,
  438,
  425,
  418,
  400,
  380,
  393,
  379,
  351,
  352,
  343,
  328,
  298,
  275,
  265,
  237,
  220,
  190,
  191,
  184,
  159,
  142,
  143,
  126,
  119,
  99,
  87,
  68,
  50,
  62,
  49,
  31,
  32,
  26,
  15,
  8,
  9,
  20,
  16,
  27,
  21,
  36,
  37,
  28,
  17,
  10,
  11,
  4,
  2]
def ciclo1 : List Nat := [
  0,
  2,
  4,
  5,
  7,
  8,
  18,
  32,
  37,
  51,
  53,
  61,
  62,
  75,
  76,
  97,
  118,
  124,
  150,
  163,
  185,
  200,
  187,
  186,
  188,
  202,
  203,
  218,
  219,
  249,
  281,
  288,
  326,
  345,
  374,
  375,
  387,
  404,
  405,
  434,
  435,
  445,
  433,
  431,
  432,
  444,
  465,
  479,
  459,
  458,
  443,
  442,
  427,
  425,
  426,
  441,
  457,
  477,
  478,
  484,
  492,
  493,
  505,
  506,
  510,
  504,
  502,
  503,
  509,
  516,
  501,
  490,
  489,
  496,
  499,
  500,
  512,
  514,
  515,
  525,
  538,
  541,
  552,
  542,
  533,
  526,
  518,
  517,
  519,
  527,
  528,
  534,
  543,
  544,
  553,
  564,
  574,
  579,
  580,
  587,
  595,
  596,
  600,
  604,
  605,
  602,
  601,
  599,
  598,
  591,
  589,
  590,
  597,
  588,
  581,
  575,
  565,
  558,
  546,
  545,
  539,
  530,
  521,
  520,
  511,
  507,
  494,
  485,
  467,
  448,
  447,
  446,
  413,
  412,
  406,
  388,
  351,
  327,
  313,
  282,
  264,
  226,
  225,
  220,
  190,
  168,
  167,
  151,
  141,
  119,
  106,
  83,
  65,
  64,
  63,
  39,
  38,
  33,
  20,
  11,
  10,
  12,
  21,
  22,
  28,
  29,
  43,
  35,
  24,
  14,
  13,
  6,
  3,
  1]

/-- Segundo ciclo de frontera (vacio si la frontera es un solo ciclo). -/
def ciclo2V : List Nat := [
  ]
def ciclo2 : List Nat := [
  ]

/-- Frontera: las aristas de los ciclos, en orden de recorrido. -/
def frontera : List Nat := ciclo1 ++ ciclo2

/-- Nivel BFS de cada cara en el grafo dual desde la cara 0. -/
def nivelD : List Nat := [
  0,
  2,
  2,
  1,
  2,
  1,
  4,
  3,
  2,
  3,
  4,
  4,
  7,
  5,
  5,
  6,
  7,
  6,
  1,
  1,
  4,
  3,
  4,
  3,
  3,
  5,
  4,
  4,
  5,
  5,
  6,
  6,
  7,
  6,
  6,
  7,
  8,
  6,
  7,
  7,
  6,
  7,
  5,
  5,
  4,
  3,
  4,
  4,
  5,
  6,
  7,
  6,
  7,
  7,
  6,
  7,
  8,
  12,
  7,
  8,
  8,
  7,
  10,
  9,
  12,
  11,
  10,
  11,
  12,
  11,
  12,
  12,
  2,
  3,
  3,
  5,
  6]

/-- Padre de cada cara en el arbol BFS del dual. -/
def dpadre : List Nat := [
  0,
  3,
  3,
  0,
  5,
  0,
  9,
  4,
  5,
  8,
  7,
  9,
  15,
  10,
  10,
  13,
  17,
  14,
  0,
  0,
  21,
  8,
  23,
  4,
  1,
  27,
  74,
  24,
  26,
  26,
  29,
  28,
  31,
  29,
  43,
  30,
  39,
  42,
  34,
  37,
  42,
  40,
  44,
  46,
  73,
  2,
  74,
  45,
  22,
  28,
  49,
  48,
  51,
  49,
  75,
  54,
  61,
  65,
  54,
  58,
  16,
  76,
  63,
  59,
  67,
  62,
  63,
  66,
  69,
  66,
  65,
  67,
  19,
  72,
  1,
  22,
  75]

/-- Una union en T: el vertice `v` cae estrictamente dentro del segmento
original `a`-`b` de una ficha. -/
structure Tj where
  v : Nat
  a : Nat
  b : Nat

/-- Las uniones en T detectadas al subdividir. -/
def tjunctions : List Tj := [
  { v := 24, a := 29, b := 18 },
  { v := 42, a := 47, b := 30 },
  { v := 51, a := 44, b := 63 },
  { v := 55, a := 66, b := 45 },
  { v := 90, a := 82, b := 101 },
  { v := 94, a := 102, b := 84 },
  { v := 95, a := 102, b := 85 },
  { v := 106, a := 120, b := 100 },
  { v := 117, a := 103, b := 124 },
  { v := 129, a := 121, b := 139 },
  { v := 132, a := 140, b := 122 },
  { v := 134, a := 141, b := 123 },
  { v := 173, a := 187, b := 161 },
  { v := 179, a := 188, b := 165 },
  { v := 194, a := 185, b := 212 },
  { v := 196, a := 186, b := 213 },
  { v := 228, a := 239, b := 215 },
  { v := 233, a := 241, b := 218 },
  { v := 245, a := 238, b := 266 },
  { v := 263, a := 242, b := 273 },
  { v := 277, a := 292, b := 267 },
  { v := 282, a := 293, b := 270 },
  { v := 285, a := 271, b := 295 },
  { v := 288, a := 297, b := 272 },
  { v := 313, a := 324, b := 296 },
  { v := 328, a := 320, b := 343 },
  { v := 333, a := 345, b := 322 },
  { v := 361, a := 346, b := 374 },
  { v := 363, a := 375, b := 347 },
  { v := 365, a := 376, b := 348 },
  { v := 381, a := 372, b := 394 },
  { v := 385, a := 397, b := 373 },
  { v := 405, a := 414, b := 396 },
  { v := 430, a := 439, b := 426 },
  { v := 477, a := 468, b := 482 },
  { v := 493, a := 491, b := 500 },
  { v := 506, a := 510, b := 501 }]

def V : Nat := coords.length
def E : Nat := 606
def F : Nat := caras.length

/-- Fila del arbol BFS del vertice `i`. -/
noncomputable def filaPadre (i : Nat) : Nat × Nat × Nat :=
  Mapa.buscar (0, 0, 0) padreMapa i

/-- Nivel del vertice `i` en el arbol del 1-esqueleto. -/
noncomputable def nivelV (i : Nat) : Nat := (filaPadre i).2.1

/-- Padre del vertice `i` en el arbol del 1-esqueleto. -/
noncomputable def par (i : Nat) : Nat := (filaPadre i).1

/-- Arista que une `i` con su padre. -/
noncomputable def aristaPadreDe (i : Nat) : Nat := (filaPadre i).2.2

/-- Padre de la cara `f` en el arbol del dual. -/
noncomputable def parD (f : Nat) : Nat := getN dpadre f

/-- Nivel de la cara `f` en el arbol del dual. -/
noncomputable def nivelDF (f : Nat) : Nat := getN nivelD f

/-- Numero de caras que usan la arista `e`. -/
noncomputable def incidencia (e : Nat) : Nat := Mapa.buscar 0 incidenciasMapa e

/-- Marca de frontera de la arista `e`. -/
noncomputable def marca (e : Nat) : Nat := Mapa.buscar 0 marcaMapa e

/-- Extremos de la arista `e`. -/
noncomputable def extremos (e : Nat) : Nat × Nat :=
  Mapa.buscar (0, 0) aristasMapa e

/-- Coordenadas del vertice `v`, reescaladas a `Pt` entero y desplazadas al
marco original. -/
noncomputable def coordDe (v : Nat) : Pt :=
  let p := Mapa.buscar (0, 0) coordsMapa v
  P (Int.ofNat (ESC * p.1) + MX) (Int.ofNat (ESC * p.2) + MY)

/-- Aristas de la cara `f`. -/
noncomputable def caraDe (f : Nat) : List Nat := getG [] caras f

/-- Arista del complejo entre los vertices `i` y `j`: algun indice de arista
tiene esos extremos. -/
def IncideA (i j : Nat) : Prop :=
  ∃ e, e < E ∧ (extremos e = (i, j) ∨ extremos e = (j, i))

/-- `true` si la lista no tiene repetidos: marca en la tabla de ceros y compara
la suma (numero de claves distintas) con la longitud. Lineal en `l` salvo el
factor `log E` de cada inserción. -/
def distintos (l : List Nat) : Bool :=
  (Mapa.suma (Mapa.marca cerosMapa l)) == l.length

/-- Recorrido lineal de un ciclo: cada paso comprueba que la arista `e` une el
vertice actual con el siguiente; al final exige volver al primero. Sin `++`,
sin `iota` y sin acceso por indice. -/
noncomputable def recorre (primero : Nat) : Nat → List Nat → List Nat → Bool
  | v, [], [] => v == primero
  | v, [], [e] =>
      let p := extremos e
      (p.1 == v && p.2 == primero) || (p.1 == primero && p.2 == v)
  | v, w :: ws, e :: es =>
      let p := extremos e
      ((p.1 == v && p.2 == w) || (p.1 == w && p.2 == v)) &&
        recorre primero w ws es
  | _, _, _ => false

/-- `true` si `vs`/`es` describen un ciclo simple cerrado de longitud positiva. -/
noncomputable def esCicloSimple (vs es : List Nat) : Bool :=
  distintos vs && distintos es && (vs.length == es.length) &&
    (vs.length != 0) &&
    (match vs with
     | [] => false
     | v0 :: resto => recorre v0 v0 resto es)

/-- `true` si las dos listas de vertices no se tocan. -/
def disjuntos (vs ws : List Nat) : Bool :=
  !(vs.any (fun v => ws.contains v))

/-- `true` si el vertice `t.v` esta estrictamente dentro del segmento original
`t.a`-`t.b` y los dos extremos son vertices del complejo. -/
noncomputable def tjOK (t : Tj) : Bool :=
  (t.v != t.a) && (t.v != t.b) && decide (t.a < V) && decide (t.b < V) &&
    decide (onSeg (coordDe t.a) (coordDe t.b) (coordDe t.v))

/-- `true` si dos caras comparten una arista. -/
noncomputable def compartenCaras (f g : Nat) : Bool :=
  (caraDe f).any (fun e => (caraDe g).contains e)

/-- Dos caras comparten una arista. -/
def Comparte (f g : Nat) : Prop :=
  ∃ e, e ∈ caraDe f ∧ e ∈ caraDe g

/-- `true` si la arista `aristaPadreDe i` une `i` con `par i`. -/
noncomputable def aristaOK (i : Nat) : Bool :=
  let e := extremos (aristaPadreDe i)
  (e.1 == i && e.2 == par i) || (e.1 == par i && e.2 == i)

/-- Certificado del arbol BFS del 1-esqueleto: el padre de cada vertice no raiz
esta en rango, tiene nivel una unidad menor y la arista testigo los une. El
nivel da la terminacion (`cadena_de_padre`). -/
noncomputable def padreOK (i : Nat) : Bool :=
  (i == 0) ||
    ((decide (aristaPadreDe i < E) && decide (par i < V)) &&
      (decide (nivelV (par i) + 1 == nivelV i) && aristaOK i))

/-- Certificado del arbol BFS del dual. -/
noncomputable def padreDOK (f : Nat) : Bool :=
  (f == 0) ||
    ((decide (parD f < F) && decide (nivelDF (parD f) + 1 == nivelDF f)) &&
      compartenCaras f (parD f))

theorem V_eq : V = 530 := by decide
theorem E_eq : E = 606 := by decide
theorem F_eq : F = 77 := by decide

/-- **Vertices distintos**: la lista de coordenadas es estrictamente creciente
en el orden lexicografico, luego no repite ningun punto. `V` cuenta vertices de
verdad. La comprobacion es una sola pasada, no el `Nodup` cuadratico. -/
theorem coords_creciente : crecientePP coords = true := by decide

/-- Consecuencia: las coordenadas son dos a dos distintas. -/
theorem coords_nodup : coords.Nodup := nodup_of_crecientePP coords_creciente

/-- **Conteo real**: la tabla de incidencias es el recuento de las aristas de
cara en el arbol; una inserción por aparición y comparación nodo a nodo. -/
theorem incidencias_histograma :
    Mapa.histograma cerosMapa caras.flatten = incidenciasMapa := by decide

/-- Caracteristica de Euler por `decide`. -/
theorem euler : V + F = E + 1 := by decide

/-- Toda arista interior es compartida: ninguna arista queda sin cara. -/
theorem incidencias_positivas :
    (iota E 0).all (fun e => decide (1 ≤ incidencia e)) = true := by decide

/-- Toda arista tiene incidencia 1 (frontera) o 2 (interior). -/
theorem incidencia_acotada :
    (iota E 0).all (fun e => decide (incidencia e ≤ 2)) = true := by decide

/-- Suma de incidencias: `2 * 432 + 174 = 77 * 13 + 37`. -/
theorem incidencias_suma :
    (iota E 0).foldl (fun acc e => acc + incidencia e) 0 = 1038 := by decide

/-- **Frontera exacta**: la marca de los ciclos coincide, arista a arista, con
el conjunto de aristas de incidencia 1. -/
theorem frontera_exacta :
    (iota E 0).all (fun e => (incidencia e == 1) == (marca e == 1)) = true := by
  decide

/-- La marca literal es exactamente el marcado de `ciclo1 ++ ciclo2`: los ciclos
recorren la frontera sin omitir ni inventar aristas. -/
theorem marca_desde_ciclos :
    Mapa.marca cerosMapa (ciclo1 ++ ciclo2) = marcaMapa := by decide

/-- Ninguna arista de frontera se recorre dos veces: los ciclos no se pisan. -/
theorem marca_acotada :
    (iota E 0).all (fun e => decide (marca e ≤ 1)) = true := by decide

/-- La marca tiene exactamente `174` aristas. -/
theorem marca_suma : marcaMapa.suma = 174 := by decide

/-- La frontera se parte en ciclos simples con vertices disjuntos. -/
theorem ciclo1_simple : esCicloSimple ciclo1V ciclo1 = true := by decide
theorem ciclo1_len : ciclo1.length = 174 := by decide
/-- Con una sola componente de frontera, el segundo ciclo es vacio. -/
theorem ciclo2_vacio : ciclo2 = [] := by decide

/-- Cada cara subdividida tiene al menos las 13 aristas de la ficha. -/
theorem caras_tamano :
    caras.all (fun c => decide (13 ≤ c.length)) = true := by decide

/-- El total de aristas de cara es `77 * 13` mas una por union en T. -/
theorem cadenas_conteo :
    (caras.foldl (fun acc c => acc + c.length) 0) = 77 * 13 + 37 := by
  decide

/-- Certificado del arbol del 1-esqueleto sobre todos los vertices. -/
theorem padre_OK : (iota V 0).all padreOK = true := by decide

theorem padre_hechos :
    (∀ i, i < V → i ≠ 0 → par i < V) ∧
    (∀ i, i < V → i ≠ 0 → nivelV (par i) + 1 = nivelV i) ∧
    (∀ i, i < V → i ≠ 0 → IncideA i (par i)) := by
  have h := List.all_eq_true.mp padre_OK
  have key : ∀ i, i < V → i ≠ 0 →
      par i < V ∧ nivelV (par i) + 1 = nivelV i ∧ IncideA i (par i) := by
    intro i hi h0
    have hmem : i ∈ iota V 0 :=
      (iota_mem V 0 i).mpr ⟨Nat.zero_le i, by omega⟩
    have h1 := h i hmem
    unfold padreOK at h1
    rcases (Bool.or_eq_true _ _).mp h1 with hz | ht
    · exact absurd (beq_iff_eq.mp hz) h0
    · rcases (Bool.and_eq_true _ _).mp ht with ⟨h12, h34⟩
      rcases (Bool.and_eq_true _ _).mp h12 with ⟨he, hp⟩
      rcases (Bool.and_eq_true _ _).mp h34 with ⟨hl, ha⟩
      refine ⟨of_decide_eq_true hp, of_decide_eq_true hl, ?_⟩
      unfold aristaOK at ha
      rcases (Bool.or_eq_true _ _).mp ha with hh | hh
      · rcases (Bool.and_eq_true _ _).mp hh with ⟨hx, hy⟩
        exact ⟨aristaPadreDe i, of_decide_eq_true he,
          Or.inl (Prod.ext (beq_iff_eq.mp hx) (beq_iff_eq.mp hy))⟩
      · rcases (Bool.and_eq_true _ _).mp hh with ⟨hx, hy⟩
        exact ⟨aristaPadreDe i, of_decide_eq_true he,
          Or.inr (Prod.ext (beq_iff_eq.mp hx) (beq_iff_eq.mp hy))⟩
  exact ⟨fun i hi h0 => (key i hi h0).1,
    fun i hi h0 => (key i hi h0).2.1,
    fun i hi h0 => (key i hi h0).2.2⟩

/-- **1-esqueleto conexo**: todo vertice esta conectado con `0`. -/
theorem conexo : ∀ i, i < V → Cadena IncideA i 0 :=
  cadena_de_padre (R := IncideA) (nivel := nivelV) (padre := par) (n := V)
    (fun i hi h0 =>
      ⟨padre_hechos.1 i hi h0,
        padre_hechos.2.1 i hi h0,
        padre_hechos.2.2 i hi h0⟩)

theorem comparte_sonoro {f g : Nat} (h : compartenCaras f g = true) :
    Comparte f g := by
  unfold compartenCaras at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e, he, List.contains_iff_mem.mp hc⟩

theorem padreD_OK : (iota F 0).all padreDOK = true := by decide

theorem padreD_hechos :
    (∀ f, f < F → f ≠ 0 → parD f < F) ∧
    (∀ f, f < F → f ≠ 0 → nivelDF (parD f) + 1 = nivelDF f) ∧
    (∀ f, f < F → f ≠ 0 → Comparte f (parD f)) := by
  have h := List.all_eq_true.mp padreD_OK
  have key : ∀ f, f < F → f ≠ 0 →
      parD f < F ∧ nivelDF (parD f) + 1 = nivelDF f ∧
        compartenCaras f (parD f) = true := by
    intro f hf h0
    have hmem : f ∈ iota F 0 :=
      (iota_mem F 0 f).mpr ⟨Nat.zero_le f, by omega⟩
    have h1 := h f hmem
    unfold padreDOK at h1
    rcases (Bool.or_eq_true _ _).mp h1 with hz | ht
    · exact absurd (beq_iff_eq.mp hz) h0
    · rcases (Bool.and_eq_true _ _).mp ht with ⟨h12, h3⟩
      rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1', h2'⟩
      exact ⟨of_decide_eq_true h1', of_decide_eq_true h2', h3⟩
  exact ⟨fun f hf h0 => (key f hf h0).1,
    fun f hf h0 => (key f hf h0).2.1,
    fun f hf h0 => comparte_sonoro (key f hf h0).2.2⟩

/-- **Dual conexo**: toda cara esta conectada con la cara `0` por aristas
compartidas. -/
theorem dual_conexo : ∀ f, f < F → Cadena Comparte f 0 :=
  cadena_de_padre (nivel := nivelDF) (padre := parD) (n := F)
    (fun f hf h0 => ⟨padreD_hechos.1 f hf h0, padreD_hechos.2.1 f hf h0,
      padreD_hechos.2.2 f hf h0⟩)

theorem tj_all : tjunctions.all tjOK = true := by decide
theorem tj_vertices_nodup :
    (tjunctions.map (fun t => t.v)).Nodup := by decide
theorem tj_conteo : tjunctions.length = 37 := by decide

/-- **Uniones en T**: cada registro es un vertice estrictamente dentro del
segmento original de una ficha, con los dos extremos entre los vertices del
complejo. No se afirma que `a`-`b` sea arista del complejo subdividido: al
subdividir, esa arista deja de existir como tal. -/
theorem tj_sonoras : ∀ t ∈ tjunctions,
    t.v ≠ t.a ∧ t.v ≠ t.b ∧ t.a < V ∧ t.b < V ∧
    onSeg (coordDe t.a) (coordDe t.b) (coordDe t.v) := by
  intro t ht
  have h := (List.all_eq_true.mp tj_all) t ht
  unfold tjOK at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h1234, h5⟩
  rcases (Bool.and_eq_true _ _).mp h1234 with ⟨h123, h4⟩
  rcases (Bool.and_eq_true _ _).mp h123 with ⟨h12, h3⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1, h2⟩
  exact ⟨fun hv => absurd hv (bne_iff_ne.mp h1),
    fun hv => absurd hv (bne_iff_ne.mp h2),
    of_decide_eq_true h3,
    of_decide_eq_true h4,
    of_decide_eq_true h5⟩

#print axioms TopologiaH15.V_eq
#print axioms TopologiaH15.coords_nodup
#print axioms TopologiaH15.incidencias_histograma
#print axioms TopologiaH15.incidencia_acotada
#print axioms TopologiaH15.euler
#print axioms TopologiaH15.frontera_exacta
#print axioms TopologiaH15.marca_desde_ciclos
#print axioms TopologiaH15.ciclo1_simple
#print axioms TopologiaH15.caras_tamano
#print axioms TopologiaH15.cadenas_conteo
#print axioms TopologiaH15.padre_hechos
#print axioms TopologiaH15.conexo
#print axioms TopologiaH15.dual_conexo
#print axioms TopologiaH15.tj_sonoras

end TopologiaH15
