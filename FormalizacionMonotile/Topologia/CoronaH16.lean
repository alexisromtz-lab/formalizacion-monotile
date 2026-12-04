import FormalizacionMonotile.Topologia.Base

/-! # CoronaH16

Generado por `scripts/generar_topologia_z12.py`; `--verificar` lo regenera y
compara. No editar a mano.

Layout de entrada: `LAYOUT_CORONA_Z12.json` (`sha256` `262fe5e2f7d2a0ca4215dc723f2a65867156b6a2c3254741f4c84313fe110de9`).
Complejo subdividido: `V = 790`, `E = 891`, `F = 101`, `chi = 0`,
`2` componente(s) de frontera (`421 + 10` aristas), `38`
uniones en T y aristas de incidencia 1 o 2. La corona H16 se obtiene de H14 anadiendo fichas por aristas exteriores: conserva el anillo (`chi = 0`, dos ciclos) y llega a 101 fichas.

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

namespace CoronaH16

open HatP1
open TopologiaZ12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Escala del layout: las coordenadas emitidas son las reales divididas por 26. -/
def ESC : Nat := 26

/-- Desplazamiento de las coordenadas emitidas: `coords` guarda `p - (MX, MY)`,
que ya es no negativo, y `coordDe` deshace el desplazamiento. -/
def MX : Int := (-3952 : Int)
def MY : Int := (-2444 : Int)

/-- Vertices del complejo, en orden estrictamente creciente tras desplazar. -/
def coords : List (Nat × Nat) := [
  (0, 0),
  (0, 2),
  (2, 0),
  (2, 4),
  (3, 1),
  (3, 3),
  (4, 6),
  (6, 0),
  (6, 4),
  (6, 6),
  (8, 2),
  (8, 4),
  (8, 8),
  (9, 1),
  (9, 3),
  (9, 5),
  (9, 7),
  (10, 10),
  (12, 4),
  (12, 8),
  (12, 10),
  (14, 6),
  (14, 8),
  (14, 12),
  (15, 5),
  (15, 7),
  (15, 9),
  (15, 11),
  (16, 14),
  (18, 8),
  (18, 12),
  (18, 14),
  (20, 10),
  (20, 12),
  (20, 16),
  (21, 9),
  (21, 11),
  (21, 13),
  (21, 15),
  (22, 18),
  (24, 12),
  (24, 16),
  (24, 18),
  (26, 14),
  (26, 16),
  (26, 20),
  (27, 13),
  (27, 15),
  (27, 17),
  (27, 19),
  (28, 22),
  (30, 16),
  (30, 20),
  (30, 22),
  (32, 18),
  (32, 20),
  (32, 24),
  (33, 17),
  (33, 19),
  (33, 21),
  (33, 23),
  (34, 26),
  (36, 20),
  (36, 24),
  (36, 26),
  (38, 22),
  (38, 24),
  (38, 28),
  (39, 21),
  (39, 23),
  (39, 25),
  (39, 27),
  (40, 30),
  (42, 24),
  (42, 28),
  (42, 30),
  (44, 26),
  (44, 28),
  (44, 32),
  (45, 25),
  (45, 27),
  (45, 29),
  (45, 31),
  (46, 34),
  (48, 28),
  (48, 32),
  (48, 34),
  (50, 30),
  (50, 32),
  (50, 36),
  (51, 29),
  (51, 31),
  (51, 33),
  (51, 35),
  (52, 38),
  (54, 32),
  (54, 36),
  (54, 38),
  (56, 34),
  (56, 36),
  (56, 40),
  (57, 33),
  (57, 35),
  (57, 37),
  (57, 39),
  (58, 42),
  (60, 36),
  (60, 40),
  (60, 42),
  (62, 38),
  (62, 40),
  (62, 44),
  (63, 37),
  (63, 39),
  (63, 41),
  (63, 43),
  (64, 46),
  (66, 40),
  (66, 44),
  (66, 46),
  (68, 42),
  (68, 44),
  (68, 48),
  (69, 41),
  (69, 43),
  (69, 45),
  (69, 47),
  (70, 50),
  (72, 44),
  (72, 48),
  (72, 50),
  (74, 46),
  (74, 48),
  (74, 52),
  (75, 45),
  (75, 47),
  (75, 49),
  (75, 51),
  (76, 54),
  (78, 48),
  (78, 52),
  (78, 54),
  (80, 50),
  (80, 52),
  (80, 56),
  (81, 49),
  (81, 51),
  (81, 53),
  (81, 55),
  (82, 58),
  (84, 52),
  (84, 56),
  (84, 58),
  (86, 54),
  (86, 56),
  (86, 60),
  (87, 53),
  (87, 55),
  (87, 57),
  (87, 59),
  (88, 62),
  (90, 56),
  (90, 60),
  (90, 62),
  (92, 58),
  (92, 60),
  (92, 64),
  (93, 57),
  (93, 59),
  (93, 61),
  (93, 63),
  (94, 66),
  (96, 60),
  (96, 64),
  (96, 66),
  (98, 62),
  (98, 64),
  (98, 68),
  (99, 61),
  (99, 63),
  (99, 65),
  (99, 67),
  (100, 70),
  (102, 64),
  (102, 68),
  (102, 70),
  (104, 66),
  (104, 68),
  (104, 72),
  (105, 65),
  (105, 67),
  (105, 69),
  (105, 71),
  (106, 74),
  (108, 68),
  (108, 72),
  (108, 74),
  (110, 70),
  (110, 72),
  (110, 76),
  (111, 69),
  (111, 71),
  (111, 73),
  (111, 75),
  (112, 78),
  (114, 72),
  (114, 76),
  (114, 78),
  (116, 74),
  (116, 76),
  (116, 80),
  (117, 73),
  (117, 75),
  (117, 77),
  (117, 79),
  (118, 82),
  (120, 76),
  (120, 80),
  (120, 82),
  (122, 78),
  (122, 80),
  (122, 84),
  (123, 77),
  (123, 79),
  (123, 81),
  (123, 83),
  (124, 86),
  (126, 80),
  (126, 84),
  (126, 86),
  (128, 82),
  (128, 84),
  (128, 88),
  (129, 81),
  (129, 83),
  (129, 85),
  (129, 87),
  (130, 90),
  (132, 84),
  (132, 88),
  (132, 90),
  (134, 86),
  (134, 88),
  (134, 92),
  (135, 85),
  (135, 87),
  (135, 89),
  (135, 91),
  (136, 94),
  (138, 88),
  (138, 92),
  (138, 94),
  (140, 90),
  (140, 92),
  (140, 96),
  (141, 89),
  (141, 91),
  (141, 93),
  (141, 95),
  (142, 98),
  (144, 92),
  (144, 96),
  (144, 98),
  (146, 94),
  (146, 96),
  (146, 100),
  (147, 93),
  (147, 95),
  (147, 97),
  (147, 99),
  (147, 103),
  (148, 102),
  (150, 82),
  (150, 84),
  (150, 94),
  (150, 96),
  (150, 100),
  (150, 102),
  (150, 104),
  (152, 82),
  (152, 86),
  (152, 94),
  (152, 98),
  (153, 83),
  (153, 85),
  (153, 89),
  (153, 95),
  (153, 97),
  (153, 99),
  (153, 103),
  (154, 80),
  (154, 88),
  (154, 92),
  (154, 100),
  (154, 104),
  (156, 78),
  (156, 80),
  (156, 82),
  (156, 86),
  (156, 88),
  (156, 90),
  (156, 92),
  (156, 94),
  (156, 98),
  (156, 100),
  (156, 102),
  (156, 104),
  (156, 106),
  (158, 84),
  (158, 96),
  (158, 100),
  (158, 104),
  (158, 108),
  (159, 77),
  (159, 79),
  (159, 83),
  (159, 85),
  (159, 89),
  (159, 91),
  (159, 95),
  (159, 97),
  (159, 99),
  (159, 103),
  (159, 105),
  (159, 107),
  (159, 111),
  (160, 78),
  (160, 82),
  (160, 86),
  (160, 90),
  (160, 94),
  (160, 110),
  (162, 80),
  (162, 82),
  (162, 84),
  (162, 86),
  (162, 88),
  (162, 92),
  (162, 94),
  (162, 96),
  (162, 100),
  (162, 102),
  (162, 104),
  (162, 108),
  (162, 110),
  (162, 112),
  (164, 90),
  (164, 94),
  (164, 98),
  (164, 102),
  (164, 106),
  (165, 79),
  (165, 81),
  (165, 85),
  (165, 89),
  (165, 91),
  (165, 95),
  (165, 97),
  (165, 99),
  (165, 101),
  (165, 105),
  (165, 107),
  (165, 111),
  (166, 80),
  (166, 84),
  (166, 88),
  (166, 100),
  (166, 108),
  (166, 112),
  (168, 82),
  (168, 84),
  (168, 86),
  (168, 88),
  (168, 90),
  (168, 92),
  (168, 94),
  (168, 98),
  (168, 100),
  (168, 102),
  (168, 104),
  (168, 106),
  (168, 108),
  (168, 110),
  (170, 80),
  (170, 84),
  (170, 92),
  (170, 96),
  (170, 104),
  (170, 108),
  (170, 112),
  (171, 81),
  (171, 85),
  (171, 87),
  (171, 91),
  (171, 93),
  (171, 95),
  (171, 97),
  (171, 101),
  (171, 103),
  (171, 107),
  (171, 111),
  (171, 113),
  (172, 86),
  (172, 90),
  (172, 98),
  (172, 102),
  (174, 78),
  (174, 80),
  (174, 82),
  (174, 84),
  (174, 88),
  (174, 90),
  (174, 92),
  (174, 96),
  (174, 98),
  (174, 100),
  (174, 104),
  (174, 106),
  (174, 108),
  (174, 110),
  (174, 112),
  (174, 114),
  (174, 116),
  (176, 78),
  (176, 82),
  (176, 94),
  (176, 98),
  (176, 102),
  (176, 106),
  (176, 110),
  (176, 114),
  (176, 118),
  (177, 79),
  (177, 81),
  (177, 85),
  (177, 87),
  (177, 89),
  (177, 93),
  (177, 95),
  (177, 97),
  (177, 101),
  (177, 103),
  (177, 107),
  (177, 109),
  (177, 113),
  (177, 115),
  (177, 117),
  (177, 121),
  (178, 76),
  (178, 84),
  (178, 88),
  (178, 92),
  (178, 108),
  (178, 120),
  (180, 74),
  (180, 76),
  (180, 78),
  (180, 82),
  (180, 84),
  (180, 86),
  (180, 88),
  (180, 90),
  (180, 92),
  (180, 94),
  (180, 98),
  (180, 100),
  (180, 102),
  (180, 104),
  (180, 106),
  (180, 110),
  (180, 112),
  (180, 114),
  (180, 118),
  (180, 120),
  (180, 122),
  (182, 80),
  (182, 84),
  (182, 88),
  (182, 92),
  (182, 96),
  (182, 100),
  (182, 104),
  (182, 112),
  (182, 116),
  (183, 73),
  (183, 75),
  (183, 79),
  (183, 81),
  (183, 85),
  (183, 89),
  (183, 93),
  (183, 95),
  (183, 97),
  (183, 101),
  (183, 103),
  (183, 107),
  (183, 109),
  (183, 111),
  (183, 115),
  (183, 117),
  (183, 121),
  (184, 74),
  (184, 78),
  (184, 98),
  (184, 106),
  (184, 110),
  (184, 118),
  (184, 122),
  (186, 76),
  (186, 78),
  (186, 80),
  (186, 82),
  (186, 84),
  (186, 86),
  (186, 88),
  (186, 90),
  (186, 92),
  (186, 96),
  (186, 98),
  (186, 100),
  (186, 104),
  (186, 106),
  (186, 108),
  (186, 110),
  (186, 112),
  (186, 114),
  (186, 116),
  (186, 118),
  (186, 120),
  (188, 74),
  (188, 78),
  (188, 82),
  (188, 86),
  (188, 90),
  (188, 94),
  (188, 102),
  (188, 114),
  (188, 118),
  (188, 122),
  (189, 75),
  (189, 79),
  (189, 83),
  (189, 85),
  (189, 89),
  (189, 91),
  (189, 93),
  (189, 95),
  (189, 97),
  (189, 101),
  (189, 103),
  (189, 107),
  (189, 111),
  (189, 113),
  (189, 117),
  (189, 121),
  (189, 123),
  (190, 84),
  (190, 96),
  (190, 100),
  (190, 104),
  (190, 108),
  (190, 112),
  (192, 74),
  (192, 76),
  (192, 78),
  (192, 80),
  (192, 82),
  (192, 86),
  (192, 88),
  (192, 90),
  (192, 94),
  (192, 96),
  (192, 98),
  (192, 100),
  (192, 102),
  (192, 104),
  (192, 106),
  (192, 108),
  (192, 110),
  (192, 114),
  (192, 116),
  (192, 118),
  (192, 120),
  (192, 122),
  (194, 76),
  (194, 80),
  (194, 88),
  (194, 92),
  (194, 108),
  (194, 112),
  (194, 116),
  (194, 120),
  (195, 75),
  (195, 77),
  (195, 79),
  (195, 83),
  (195, 85),
  (195, 87),
  (195, 91),
  (195, 93),
  (195, 97),
  (195, 101),
  (195, 105),
  (195, 107),
  (195, 111),
  (195, 113),
  (195, 117),
  (196, 74),
  (196, 82),
  (196, 86),
  (196, 94),
  (196, 98),
  (196, 102),
  (196, 106),
  (196, 118),
  (198, 72),
  (198, 74),
  (198, 76),
  (198, 80),
  (198, 82),
  (198, 84),
  (198, 86),
  (198, 88),
  (198, 90),
  (198, 92),
  (198, 94),
  (198, 96),
  (198, 98),
  (198, 100),
  (198, 102),
  (198, 104),
  (198, 108),
  (198, 110),
  (198, 112),
  (198, 114),
  (198, 116),
  (200, 78),
  (200, 90),
  (200, 94),
  (200, 98),
  (200, 102),
  (200, 110),
  (200, 114),
  (201, 71),
  (201, 73),
  (201, 77),
  (201, 79),
  (201, 83),
  (201, 87),
  (201, 89),
  (201, 93),
  (201, 97),
  (201, 99),
  (201, 101),
  (201, 105),
  (201, 107),
  (201, 113),
  (202, 72),
  (202, 76),
  (202, 80),
  (202, 84),
  (202, 88),
  (202, 104),
  (202, 108),
  (204, 74),
  (204, 76),
  (204, 78),
  (204, 80),
  (204, 82),
  (204, 84),
  (204, 86),
  (204, 90),
  (204, 92),
  (204, 94),
  (204, 96),
  (204, 98),
  (204, 106),
  (204, 108),
  (206, 84),
  (206, 88),
  (206, 92),
  (206, 96),
  (207, 73),
  (207, 75),
  (207, 79),
  (207, 83),
  (207, 87),
  (207, 89),
  (207, 93),
  (208, 74),
  (208, 78),
  (208, 82),
  (208, 94),
  (210, 76),
  (210, 78),
  (210, 80),
  (210, 82),
  (210, 84),
  (210, 86),
  (210, 88),
  (210, 90),
  (210, 92),
  (212, 74),
  (212, 78),
  (212, 82),
  (212, 86),
  (212, 90),
  (213, 75),
  (213, 79),
  (213, 81),
  (213, 83),
  (213, 89),
  (214, 80),
  (214, 84),
  (216, 72),
  (216, 74),
  (216, 76),
  (216, 78),
  (216, 82),
  (216, 84),
  (216, 86),
  (218, 72),
  (218, 76),
  (219, 73),
  (219, 75),
  (219, 79),
  (219, 81),
  (219, 85),
  (219, 87),
  (220, 70),
  (220, 78),
  (220, 82),
  (220, 86),
  (222, 68),
  (222, 70),
  (222, 72),
  (222, 76),
  (222, 78),
  (222, 80),
  (222, 82),
  (222, 84),
  (224, 74),
  (224, 78),
  (224, 82),
  (225, 67),
  (225, 69),
  (225, 73),
  (225, 75),
  (225, 79),
  (225, 83),
  (226, 68),
  (226, 72),
  (228, 70),
  (228, 72),
  (228, 74),
  (228, 76),
  (228, 78),
  (228, 80),
  (228, 82),
  (230, 68),
  (230, 72),
  (230, 76),
  (230, 80),
  (230, 84),
  (231, 69),
  (231, 73),
  (231, 77),
  (231, 79),
  (231, 83),
  (231, 85),
  (232, 78),
  (234, 68),
  (234, 70),
  (234, 72),
  (234, 74),
  (234, 76),
  (234, 80),
  (234, 82),
  (234, 84),
  (236, 70),
  (236, 74),
  (236, 82),
  (237, 69),
  (237, 73),
  (237, 77),
  (237, 79),
  (238, 76),
  (238, 80),
  (240, 78),
  (240, 80)]

/-- Las mismas coordenadas como tabla de acceso logaritmico. -/
def coordsMapa : Mapa (Nat × Nat) := (Mapa.nodo 395
  (Mapa.nodo 197
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (0, 0) Mapa.hoja) (0, 2) (Mapa.nodo 0 Mapa.hoja (2, 0) Mapa.hoja)) (2, 4) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (3, 1) Mapa.hoja) (3, 3) Mapa.hoja)) (4, 6) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (6, 0) Mapa.hoja) (6, 4) Mapa.hoja) (6, 6) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (8, 2) Mapa.hoja) (8, 4) Mapa.hoja)))
            (8, 8)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (9, 1) Mapa.hoja) (9, 3) Mapa.hoja) (9, 5) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (9, 7) Mapa.hoja) (10, 10) Mapa.hoja)) (12, 4) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (12, 8) Mapa.hoja) (12, 10) Mapa.hoja) (14, 6) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (14, 8) Mapa.hoja) (14, 12) Mapa.hoja))))
          (15, 5)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 7) Mapa.hoja) (15, 9) (Mapa.nodo 0 Mapa.hoja (15, 11) Mapa.hoja)) (16, 14) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (18, 8) Mapa.hoja) (18, 12) Mapa.hoja)) (18, 14) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (20, 10) Mapa.hoja) (20, 12) Mapa.hoja) (20, 16) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 9) Mapa.hoja) (21, 11) Mapa.hoja)))
            (21, 13)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 15) Mapa.hoja) (22, 18) Mapa.hoja) (24, 12) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (24, 16) Mapa.hoja) (24, 18) Mapa.hoja)) (26, 14) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (26, 16) Mapa.hoja) (26, 20) Mapa.hoja) (27, 13) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (27, 15) Mapa.hoja) (27, 17) Mapa.hoja)))))
        (27, 19)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (28, 22) Mapa.hoja) (30, 16) (Mapa.nodo 0 Mapa.hoja (30, 20) Mapa.hoja)) (30, 22) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (32, 18) Mapa.hoja) (32, 20) Mapa.hoja)) (32, 24) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (33, 17) Mapa.hoja) (33, 19) Mapa.hoja) (33, 21) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (33, 23) Mapa.hoja) (34, 26) Mapa.hoja)))
            (36, 20)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (36, 24) Mapa.hoja) (36, 26) Mapa.hoja) (38, 22) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (38, 24) Mapa.hoja) (38, 28) Mapa.hoja)) (39, 21) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (39, 23) Mapa.hoja) (39, 25) Mapa.hoja) (39, 27) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (40, 30) Mapa.hoja) (42, 24) Mapa.hoja))))
          (42, 28)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 30) Mapa.hoja) (44, 26) Mapa.hoja) (44, 28) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (44, 32) Mapa.hoja) (45, 25) Mapa.hoja)) (45, 27) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 29) Mapa.hoja) (45, 31) Mapa.hoja) (46, 34) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (48, 28) Mapa.hoja) (48, 32) Mapa.hoja)))
            (48, 34)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (50, 30) Mapa.hoja) (50, 32) Mapa.hoja) (50, 36) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 29) Mapa.hoja) (51, 31) Mapa.hoja)) (51, 33) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 35) Mapa.hoja) (52, 38) Mapa.hoja) (54, 32) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (54, 36) Mapa.hoja) (54, 38) Mapa.hoja))))))
      (56, 34)
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (56, 36) Mapa.hoja) (56, 40) (Mapa.nodo 0 Mapa.hoja (57, 33) Mapa.hoja)) (57, 35) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 37) Mapa.hoja) (57, 39) Mapa.hoja)) (58, 42) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (60, 36) Mapa.hoja) (60, 40) Mapa.hoja) (60, 42) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (62, 38) Mapa.hoja) (62, 40) Mapa.hoja)))
            (62, 44)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 37) Mapa.hoja) (63, 39) Mapa.hoja) (63, 41) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 43) Mapa.hoja) (64, 46) Mapa.hoja)) (66, 40) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (66, 44) Mapa.hoja) (66, 46) Mapa.hoja) (68, 42) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (68, 44) Mapa.hoja) (68, 48) Mapa.hoja))))
          (69, 41)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (69, 43) Mapa.hoja) (69, 45) (Mapa.nodo 0 Mapa.hoja (69, 47) Mapa.hoja)) (70, 50) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (72, 44) Mapa.hoja) (72, 48) Mapa.hoja)) (72, 50) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (74, 46) Mapa.hoja) (74, 48) Mapa.hoja) (74, 52) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (75, 45) Mapa.hoja) (75, 47) Mapa.hoja)))
            (75, 49)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (75, 51) Mapa.hoja) (76, 54) Mapa.hoja) (78, 48) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (78, 52) Mapa.hoja) (78, 54) Mapa.hoja)) (80, 50) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (80, 52) Mapa.hoja) (80, 56) Mapa.hoja) (81, 49) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (81, 51) Mapa.hoja) (81, 53) Mapa.hoja)))))
        (81, 55)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (82, 58) Mapa.hoja) (84, 52) (Mapa.nodo 0 Mapa.hoja (84, 56) Mapa.hoja)) (84, 58) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (86, 54) Mapa.hoja) (86, 56) Mapa.hoja)) (86, 60) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (87, 53) Mapa.hoja) (87, 55) Mapa.hoja) (87, 57) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (87, 59) Mapa.hoja) (88, 62) Mapa.hoja)))
            (90, 56)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (90, 60) Mapa.hoja) (90, 62) Mapa.hoja) (92, 58) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (92, 60) Mapa.hoja) (92, 64) Mapa.hoja)) (93, 57) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (93, 59) Mapa.hoja) (93, 61) Mapa.hoja) (93, 63) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (94, 66) Mapa.hoja) (96, 60) Mapa.hoja))))
          (96, 64)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (96, 66) Mapa.hoja) (98, 62) Mapa.hoja) (98, 64) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (98, 68) Mapa.hoja) (99, 61) Mapa.hoja)) (99, 63) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (99, 65) Mapa.hoja) (99, 67) Mapa.hoja) (100, 70) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (102, 64) Mapa.hoja) (102, 68) Mapa.hoja)))
            (102, 70)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (104, 66) Mapa.hoja) (104, 68) Mapa.hoja) (104, 72) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (105, 65) Mapa.hoja) (105, 67) Mapa.hoja)) (105, 69) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (105, 71) Mapa.hoja) (106, 74) Mapa.hoja) (108, 68) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (108, 72) Mapa.hoja) (108, 74) Mapa.hoja)))))))
    (110, 70)
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (110, 72) Mapa.hoja) (110, 76) (Mapa.nodo 0 Mapa.hoja (111, 69) Mapa.hoja)) (111, 71) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (111, 73) Mapa.hoja) (111, 75) Mapa.hoja)) (112, 78) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (114, 72) Mapa.hoja) (114, 76) Mapa.hoja) (114, 78) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (116, 74) Mapa.hoja) (116, 76) Mapa.hoja)))
            (116, 80)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (117, 73) Mapa.hoja) (117, 75) Mapa.hoja) (117, 77) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (117, 79) Mapa.hoja) (118, 82) Mapa.hoja)) (120, 76) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (120, 80) Mapa.hoja) (120, 82) Mapa.hoja) (122, 78) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (122, 80) Mapa.hoja) (122, 84) Mapa.hoja))))
          (123, 77)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (123, 79) Mapa.hoja) (123, 81) (Mapa.nodo 0 Mapa.hoja (123, 83) Mapa.hoja)) (124, 86) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (126, 80) Mapa.hoja) (126, 84) Mapa.hoja)) (126, 86) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (128, 82) Mapa.hoja) (128, 84) Mapa.hoja) (128, 88) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (129, 81) Mapa.hoja) (129, 83) Mapa.hoja)))
            (129, 85)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (129, 87) Mapa.hoja) (130, 90) Mapa.hoja) (132, 84) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (132, 88) Mapa.hoja) (132, 90) Mapa.hoja)) (134, 86) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (134, 88) Mapa.hoja) (134, 92) Mapa.hoja) (135, 85) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (135, 87) Mapa.hoja) (135, 89) Mapa.hoja)))))
        (135, 91)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (136, 94) Mapa.hoja) (138, 88) (Mapa.nodo 0 Mapa.hoja (138, 92) Mapa.hoja)) (138, 94) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (140, 90) Mapa.hoja) (140, 92) Mapa.hoja)) (140, 96) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (141, 89) Mapa.hoja) (141, 91) Mapa.hoja) (141, 93) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (141, 95) Mapa.hoja) (142, 98) Mapa.hoja)))
            (144, 92)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (144, 96) Mapa.hoja) (144, 98) Mapa.hoja) (146, 94) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (146, 96) Mapa.hoja) (146, 100) Mapa.hoja)) (147, 93) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (147, 95) Mapa.hoja) (147, 97) Mapa.hoja) (147, 99) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (147, 103) Mapa.hoja) (148, 102) Mapa.hoja))))
          (150, 82)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (150, 84) Mapa.hoja) (150, 94) Mapa.hoja) (150, 96) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (150, 100) Mapa.hoja) (150, 102) Mapa.hoja)) (150, 104) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (152, 82) Mapa.hoja) (152, 86) Mapa.hoja) (152, 94) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (152, 98) Mapa.hoja) (153, 83) Mapa.hoja)))
            (153, 85)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (153, 89) Mapa.hoja) (153, 95) Mapa.hoja) (153, 97) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (153, 99) Mapa.hoja) (153, 103) Mapa.hoja)) (154, 80) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (154, 88) Mapa.hoja) (154, 92) Mapa.hoja) (154, 100) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (154, 104) Mapa.hoja) (156, 78) Mapa.hoja))))))
      (156, 80)
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 82) Mapa.hoja) (156, 86) (Mapa.nodo 0 Mapa.hoja (156, 88) Mapa.hoja)) (156, 90) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 92) Mapa.hoja) (156, 94) Mapa.hoja)) (156, 98) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 100) Mapa.hoja) (156, 102) Mapa.hoja) (156, 104) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 106) Mapa.hoja) (158, 84) Mapa.hoja)))
            (158, 96)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (158, 100) Mapa.hoja) (158, 104) Mapa.hoja) (158, 108) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (159, 77) Mapa.hoja) (159, 79) Mapa.hoja)) (159, 83) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (159, 85) Mapa.hoja) (159, 89) Mapa.hoja) (159, 91) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (159, 95) Mapa.hoja) (159, 97) Mapa.hoja))))
          (159, 99)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (159, 103) Mapa.hoja) (159, 105) (Mapa.nodo 0 Mapa.hoja (159, 107) Mapa.hoja)) (159, 111) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (160, 78) Mapa.hoja) (160, 82) Mapa.hoja)) (160, 86) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (160, 90) Mapa.hoja) (160, 94) Mapa.hoja) (160, 110) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 80) Mapa.hoja) (162, 82) Mapa.hoja)))
            (162, 84)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 86) Mapa.hoja) (162, 88) Mapa.hoja) (162, 92) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 94) Mapa.hoja) (162, 96) Mapa.hoja)) (162, 100) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 102) Mapa.hoja) (162, 104) Mapa.hoja) (162, 108) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 110) Mapa.hoja) (162, 112) Mapa.hoja)))))
        (164, 90)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (164, 94) Mapa.hoja) (164, 98) (Mapa.nodo 0 Mapa.hoja (164, 102) Mapa.hoja)) (164, 106) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (165, 79) Mapa.hoja) (165, 81) Mapa.hoja)) (165, 85) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (165, 89) Mapa.hoja) (165, 91) Mapa.hoja) (165, 95) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (165, 97) Mapa.hoja) (165, 99) Mapa.hoja)))
            (165, 101)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (165, 105) Mapa.hoja) (165, 107) Mapa.hoja) (165, 111) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (166, 80) Mapa.hoja) (166, 84) Mapa.hoja)) (166, 88) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (166, 100) Mapa.hoja) (166, 108) Mapa.hoja) (166, 112) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (168, 82) Mapa.hoja) (168, 84) Mapa.hoja))))
          (168, 86)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (168, 88) Mapa.hoja) (168, 90) Mapa.hoja) (168, 92) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (168, 94) Mapa.hoja) (168, 98) Mapa.hoja)) (168, 100) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (168, 102) Mapa.hoja) (168, 104) Mapa.hoja) (168, 106) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (168, 108) Mapa.hoja) (168, 110) Mapa.hoja)))
            (170, 80)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (170, 84) Mapa.hoja) (170, 92) Mapa.hoja) (170, 96) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (170, 104) Mapa.hoja) (170, 108) Mapa.hoja)) (170, 112) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (171, 81) Mapa.hoja) (171, 85) Mapa.hoja) (171, 87) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (171, 91) Mapa.hoja) (171, 93) Mapa.hoja))))))))
  (171, 95)
  (Mapa.nodo 197
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (171, 97) Mapa.hoja) (171, 101) (Mapa.nodo 0 Mapa.hoja (171, 103) Mapa.hoja)) (171, 107) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (171, 111) Mapa.hoja) (171, 113) Mapa.hoja)) (172, 86) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (172, 90) Mapa.hoja) (172, 98) Mapa.hoja) (172, 102) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (174, 78) Mapa.hoja) (174, 80) Mapa.hoja)))
            (174, 82)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (174, 84) Mapa.hoja) (174, 88) Mapa.hoja) (174, 90) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (174, 92) Mapa.hoja) (174, 96) Mapa.hoja)) (174, 98) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (174, 100) Mapa.hoja) (174, 104) Mapa.hoja) (174, 106) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (174, 108) Mapa.hoja) (174, 110) Mapa.hoja))))
          (174, 112)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (174, 114) Mapa.hoja) (174, 116) (Mapa.nodo 0 Mapa.hoja (176, 78) Mapa.hoja)) (176, 82) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (176, 94) Mapa.hoja) (176, 98) Mapa.hoja)) (176, 102) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (176, 106) Mapa.hoja) (176, 110) Mapa.hoja) (176, 114) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (176, 118) Mapa.hoja) (177, 79) Mapa.hoja)))
            (177, 81)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (177, 85) Mapa.hoja) (177, 87) Mapa.hoja) (177, 89) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (177, 93) Mapa.hoja) (177, 95) Mapa.hoja)) (177, 97) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (177, 101) Mapa.hoja) (177, 103) Mapa.hoja) (177, 107) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (177, 109) Mapa.hoja) (177, 113) Mapa.hoja)))))
        (177, 115)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (177, 117) Mapa.hoja) (177, 121) (Mapa.nodo 0 Mapa.hoja (178, 76) Mapa.hoja)) (178, 84) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (178, 88) Mapa.hoja) (178, 92) Mapa.hoja)) (178, 108) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (178, 120) Mapa.hoja) (180, 74) Mapa.hoja) (180, 76) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 78) Mapa.hoja) (180, 82) Mapa.hoja)))
            (180, 84)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 86) Mapa.hoja) (180, 88) Mapa.hoja) (180, 90) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 92) Mapa.hoja) (180, 94) Mapa.hoja)) (180, 98) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 100) Mapa.hoja) (180, 102) Mapa.hoja) (180, 104) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 106) Mapa.hoja) (180, 110) Mapa.hoja))))
          (180, 112)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 114) Mapa.hoja) (180, 118) Mapa.hoja) (180, 120) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 122) Mapa.hoja) (182, 80) Mapa.hoja)) (182, 84) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (182, 88) Mapa.hoja) (182, 92) Mapa.hoja) (182, 96) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (182, 100) Mapa.hoja) (182, 104) Mapa.hoja)))
            (182, 112)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (182, 116) Mapa.hoja) (183, 73) Mapa.hoja) (183, 75) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 79) Mapa.hoja) (183, 81) Mapa.hoja)) (183, 85) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 89) Mapa.hoja) (183, 93) Mapa.hoja) (183, 95) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 97) Mapa.hoja) (183, 101) Mapa.hoja))))))
      (183, 103)
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 107) Mapa.hoja) (183, 109) (Mapa.nodo 0 Mapa.hoja (183, 111) Mapa.hoja)) (183, 115) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 117) Mapa.hoja) (183, 121) Mapa.hoja)) (184, 74) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (184, 78) Mapa.hoja) (184, 98) Mapa.hoja) (184, 106) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (184, 110) Mapa.hoja) (184, 118) Mapa.hoja)))
            (184, 122)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 76) Mapa.hoja) (186, 78) Mapa.hoja) (186, 80) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 82) Mapa.hoja) (186, 84) Mapa.hoja)) (186, 86) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 88) Mapa.hoja) (186, 90) Mapa.hoja) (186, 92) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 96) Mapa.hoja) (186, 98) Mapa.hoja))))
          (186, 100)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 104) Mapa.hoja) (186, 106) (Mapa.nodo 0 Mapa.hoja (186, 108) Mapa.hoja)) (186, 110) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 112) Mapa.hoja) (186, 114) Mapa.hoja)) (186, 116) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (186, 118) Mapa.hoja) (186, 120) Mapa.hoja) (188, 74) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (188, 78) Mapa.hoja) (188, 82) Mapa.hoja)))
            (188, 86)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (188, 90) Mapa.hoja) (188, 94) Mapa.hoja) (188, 102) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (188, 114) Mapa.hoja) (188, 118) Mapa.hoja)) (188, 122) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 75) Mapa.hoja) (189, 79) Mapa.hoja) (189, 83) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 85) Mapa.hoja) (189, 89) Mapa.hoja)))))
        (189, 91)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 93) Mapa.hoja) (189, 95) (Mapa.nodo 0 Mapa.hoja (189, 97) Mapa.hoja)) (189, 101) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 103) Mapa.hoja) (189, 107) Mapa.hoja)) (189, 111) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 113) Mapa.hoja) (189, 117) Mapa.hoja) (189, 121) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 123) Mapa.hoja) (190, 84) Mapa.hoja)))
            (190, 96)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (190, 100) Mapa.hoja) (190, 104) Mapa.hoja) (190, 108) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (190, 112) Mapa.hoja) (192, 74) Mapa.hoja)) (192, 76) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 78) Mapa.hoja) (192, 80) Mapa.hoja) (192, 82) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 86) Mapa.hoja) (192, 88) Mapa.hoja))))
          (192, 90)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 94) Mapa.hoja) (192, 96) Mapa.hoja) (192, 98) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 100) Mapa.hoja) (192, 102) Mapa.hoja)) (192, 104) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 106) Mapa.hoja) (192, 108) Mapa.hoja) (192, 110) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 114) Mapa.hoja) (192, 116) Mapa.hoja)))
            (192, 118)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (192, 120) Mapa.hoja) (192, 122) Mapa.hoja) (194, 76) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (194, 80) Mapa.hoja) (194, 88) Mapa.hoja)) (194, 92) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (194, 108) Mapa.hoja) (194, 112) Mapa.hoja) (194, 116) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (194, 120) Mapa.hoja) (195, 75) Mapa.hoja)))))))
    (195, 77)
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (195, 79) Mapa.hoja) (195, 83) (Mapa.nodo 0 Mapa.hoja (195, 85) Mapa.hoja)) (195, 87) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (195, 91) Mapa.hoja) (195, 93) Mapa.hoja)) (195, 97) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (195, 101) Mapa.hoja) (195, 105) Mapa.hoja) (195, 107) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (195, 111) Mapa.hoja) (195, 113) Mapa.hoja)))
            (195, 117)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (196, 74) Mapa.hoja) (196, 82) Mapa.hoja) (196, 86) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (196, 94) Mapa.hoja) (196, 98) Mapa.hoja)) (196, 102) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (196, 106) Mapa.hoja) (196, 118) Mapa.hoja) (198, 72) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 74) Mapa.hoja) (198, 76) Mapa.hoja))))
          (198, 80)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 82) Mapa.hoja) (198, 84) (Mapa.nodo 0 Mapa.hoja (198, 86) Mapa.hoja)) (198, 88) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 90) Mapa.hoja) (198, 92) Mapa.hoja)) (198, 94) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 96) Mapa.hoja) (198, 98) Mapa.hoja) (198, 100) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 102) Mapa.hoja) (198, 104) Mapa.hoja)))
            (198, 108)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 110) Mapa.hoja) (198, 112) Mapa.hoja) (198, 114) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 116) Mapa.hoja) (200, 78) Mapa.hoja)) (200, 90) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (200, 94) Mapa.hoja) (200, 98) Mapa.hoja) (200, 102) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (200, 110) Mapa.hoja) (200, 114) Mapa.hoja)))))
        (201, 71)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (201, 73) Mapa.hoja) (201, 77) (Mapa.nodo 0 Mapa.hoja (201, 79) Mapa.hoja)) (201, 83) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (201, 87) Mapa.hoja) (201, 89) Mapa.hoja)) (201, 93) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (201, 97) Mapa.hoja) (201, 99) Mapa.hoja) (201, 101) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (201, 105) Mapa.hoja) (201, 107) Mapa.hoja)))
            (201, 113)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (202, 72) Mapa.hoja) (202, 76) Mapa.hoja) (202, 80) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (202, 84) Mapa.hoja) (202, 88) Mapa.hoja)) (202, 104) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (202, 108) Mapa.hoja) (204, 74) Mapa.hoja) (204, 76) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (204, 78) Mapa.hoja) (204, 80) Mapa.hoja))))
          (204, 82)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (204, 84) Mapa.hoja) (204, 86) Mapa.hoja) (204, 90) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (204, 92) Mapa.hoja) (204, 94) Mapa.hoja)) (204, 96) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (204, 98) Mapa.hoja) (204, 106) Mapa.hoja) (204, 108) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (206, 84) Mapa.hoja) (206, 88) Mapa.hoja)))
            (206, 92)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (206, 96) Mapa.hoja) (207, 73) Mapa.hoja) (207, 75) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (207, 79) Mapa.hoja) (207, 83) Mapa.hoja)) (207, 87) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (207, 89) Mapa.hoja) (207, 93) Mapa.hoja) (208, 74) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (208, 78) Mapa.hoja) (208, 82) Mapa.hoja))))))
      (208, 94)
      (Mapa.nodo 48
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (210, 76) Mapa.hoja) (210, 78) (Mapa.nodo 0 Mapa.hoja (210, 80) Mapa.hoja)) (210, 82) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (210, 84) Mapa.hoja) (210, 86) Mapa.hoja)) (210, 88) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (210, 90) Mapa.hoja) (210, 92) Mapa.hoja) (212, 74) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (212, 78) Mapa.hoja) (212, 82) Mapa.hoja)))
            (212, 86)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (212, 90) Mapa.hoja) (213, 75) Mapa.hoja) (213, 79) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (213, 81) Mapa.hoja) (213, 83) Mapa.hoja)) (213, 89) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (214, 80) Mapa.hoja) (214, 84) Mapa.hoja) (216, 72) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (216, 74) Mapa.hoja) (216, 76) Mapa.hoja))))
          (216, 78)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (216, 82) Mapa.hoja) (216, 84) Mapa.hoja) (216, 86) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (218, 72) Mapa.hoja) (218, 76) Mapa.hoja)) (219, 73) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (219, 75) Mapa.hoja) (219, 79) Mapa.hoja) (219, 81) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (219, 85) Mapa.hoja) (219, 87) Mapa.hoja)))
            (220, 70)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (220, 78) Mapa.hoja) (220, 82) Mapa.hoja) (220, 86) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (222, 68) Mapa.hoja) (222, 70) Mapa.hoja)) (222, 72) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (222, 76) Mapa.hoja) (222, 78) Mapa.hoja) (222, 80) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (222, 82) Mapa.hoja) (222, 84) Mapa.hoja)))))
        (224, 74)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (224, 78) Mapa.hoja) (224, 82) (Mapa.nodo 0 Mapa.hoja (225, 67) Mapa.hoja)) (225, 69) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (225, 73) Mapa.hoja) (225, 75) Mapa.hoja)) (225, 79) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (225, 83) Mapa.hoja) (226, 68) Mapa.hoja) (226, 72) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (228, 70) Mapa.hoja) (228, 72) Mapa.hoja)))
            (228, 74)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (228, 76) Mapa.hoja) (228, 78) Mapa.hoja) (228, 80) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (228, 82) Mapa.hoja) (230, 68) Mapa.hoja)) (230, 72) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (230, 76) Mapa.hoja) (230, 80) Mapa.hoja) (230, 84) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (231, 69) Mapa.hoja) (231, 73) Mapa.hoja))))
          (231, 77)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (231, 79) Mapa.hoja) (231, 83) Mapa.hoja) (231, 85) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (232, 78) Mapa.hoja) (234, 68) Mapa.hoja)) (234, 70) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (234, 72) Mapa.hoja) (234, 74) Mapa.hoja) (234, 76) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (234, 80) Mapa.hoja) (234, 82) Mapa.hoja)))
            (234, 84)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (236, 70) Mapa.hoja) (236, 74) Mapa.hoja) (236, 82) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (237, 69) Mapa.hoja) (237, 73) Mapa.hoja)) (237, 77) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (237, 79) Mapa.hoja) (238, 76) Mapa.hoja) (238, 80) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (240, 78) Mapa.hoja) (240, 80) Mapa.hoja)))))))))

/-- Extremos de cada arista, como tabla de acceso logaritmico. -/
def aristasMapa : Mapa (Nat × Nat) := (Mapa.nodo 445
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (0, 1) Mapa.hoja) (0, 2) (Mapa.nodo 0 Mapa.hoja (1, 5) Mapa.hoja)) (2, 4) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (3, 5) Mapa.hoja) (3, 6) Mapa.hoja)) (4, 7) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (6, 9) Mapa.hoja) (7, 13) (Mapa.nodo 0 Mapa.hoja (8, 9) Mapa.hoja)) (8, 11) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (8, 14) Mapa.hoja) (9, 16) Mapa.hoja)))
            (10, 13)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (10, 14) Mapa.hoja) (11, 15) (Mapa.nodo 0 Mapa.hoja (12, 16) Mapa.hoja)) (12, 17) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (15, 18) Mapa.hoja) (17, 20) Mapa.hoja)) (18, 24) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (19, 20) Mapa.hoja) (19, 22) (Mapa.nodo 0 Mapa.hoja (19, 25) Mapa.hoja)) (20, 27) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (21, 24) Mapa.hoja) (21, 25) Mapa.hoja))))
          (22, 26)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (23, 27) Mapa.hoja) (23, 28) (Mapa.nodo 0 Mapa.hoja (26, 29) Mapa.hoja)) (28, 31) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (29, 35) Mapa.hoja) (30, 31) Mapa.hoja)) (30, 33) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (30, 36) Mapa.hoja) (31, 38) (Mapa.nodo 0 Mapa.hoja (32, 35) Mapa.hoja)) (32, 36) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (33, 37) Mapa.hoja) (34, 38) Mapa.hoja)))
            (34, 39)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (37, 40) Mapa.hoja) (39, 42) (Mapa.nodo 0 Mapa.hoja (40, 46) Mapa.hoja)) (41, 42) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (41, 44) Mapa.hoja) (41, 47) Mapa.hoja)) (42, 49) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (43, 46) Mapa.hoja) (43, 47) (Mapa.nodo 0 Mapa.hoja (44, 48) Mapa.hoja)) (45, 49) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 50) Mapa.hoja) (48, 51) Mapa.hoja)))))
        (50, 53)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 57) Mapa.hoja) (52, 53) (Mapa.nodo 0 Mapa.hoja (52, 55) Mapa.hoja)) (52, 58) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (53, 60) Mapa.hoja) (54, 57) Mapa.hoja)) (54, 58) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (55, 59) Mapa.hoja) (56, 60) (Mapa.nodo 0 Mapa.hoja (56, 61) Mapa.hoja)) (59, 62) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (61, 64) Mapa.hoja) (62, 68) Mapa.hoja)))
            (63, 64)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 66) Mapa.hoja) (63, 69) (Mapa.nodo 0 Mapa.hoja (64, 71) Mapa.hoja)) (65, 68) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (65, 69) Mapa.hoja) (66, 70) Mapa.hoja)) (67, 71) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (67, 72) Mapa.hoja) (70, 73) (Mapa.nodo 0 Mapa.hoja (72, 75) Mapa.hoja)) (73, 79) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (74, 75) Mapa.hoja) (74, 77) Mapa.hoja))))
          (74, 80)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (75, 82) Mapa.hoja) (76, 79) (Mapa.nodo 0 Mapa.hoja (76, 80) Mapa.hoja)) (77, 81) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (78, 82) Mapa.hoja) (78, 83) Mapa.hoja)) (81, 84) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (83, 86) Mapa.hoja) (84, 90) (Mapa.nodo 0 Mapa.hoja (85, 86) Mapa.hoja)) (85, 88) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (85, 91) Mapa.hoja) (86, 93) Mapa.hoja)))
            (87, 90)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (87, 91) Mapa.hoja) (88, 92) (Mapa.nodo 0 Mapa.hoja (89, 93) Mapa.hoja)) (89, 94) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (92, 95) Mapa.hoja) (94, 97) Mapa.hoja)) (95, 101) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (96, 97) Mapa.hoja) (96, 99) (Mapa.nodo 0 Mapa.hoja (96, 102) Mapa.hoja)) (97, 104) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (98, 101) Mapa.hoja) (98, 102) Mapa.hoja))))))
      (99, 103)
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (100, 104) Mapa.hoja) (100, 105) (Mapa.nodo 0 Mapa.hoja (103, 106) Mapa.hoja)) (105, 108) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (106, 112) Mapa.hoja) (107, 108) Mapa.hoja)) (107, 110) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (107, 113) Mapa.hoja) (108, 115) (Mapa.nodo 0 Mapa.hoja (109, 112) Mapa.hoja)) (109, 113) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (110, 114) Mapa.hoja) (111, 115) Mapa.hoja)))
            (111, 116)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (114, 117) Mapa.hoja) (116, 119) (Mapa.nodo 0 Mapa.hoja (117, 123) Mapa.hoja)) (118, 119) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (118, 121) Mapa.hoja) (118, 124) Mapa.hoja)) (119, 126) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (120, 123) Mapa.hoja) (120, 124) (Mapa.nodo 0 Mapa.hoja (121, 125) Mapa.hoja)) (122, 126) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (122, 127) Mapa.hoja) (125, 128) Mapa.hoja))))
          (127, 130)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (128, 134) Mapa.hoja) (129, 130) (Mapa.nodo 0 Mapa.hoja (129, 132) Mapa.hoja)) (129, 135) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (130, 137) Mapa.hoja) (131, 134) Mapa.hoja)) (131, 135) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (132, 136) Mapa.hoja) (133, 137) (Mapa.nodo 0 Mapa.hoja (133, 138) Mapa.hoja)) (136, 139) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (138, 141) Mapa.hoja) (139, 145) Mapa.hoja)))
            (140, 141)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (140, 143) Mapa.hoja) (140, 146) (Mapa.nodo 0 Mapa.hoja (141, 148) Mapa.hoja)) (142, 145) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (142, 146) Mapa.hoja) (143, 147) Mapa.hoja)) (144, 148) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (144, 149) Mapa.hoja) (147, 150) (Mapa.nodo 0 Mapa.hoja (149, 152) Mapa.hoja)) (150, 156) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (151, 152) Mapa.hoja) (151, 154) Mapa.hoja)))))
        (151, 157)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (152, 159) Mapa.hoja) (153, 156) (Mapa.nodo 0 Mapa.hoja (153, 157) Mapa.hoja)) (154, 158) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (155, 159) Mapa.hoja) (155, 160) Mapa.hoja)) (158, 161) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (160, 163) Mapa.hoja) (161, 167) (Mapa.nodo 0 Mapa.hoja (162, 163) Mapa.hoja)) (162, 165) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 168) Mapa.hoja) (163, 170) Mapa.hoja)))
            (164, 167)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (164, 168) Mapa.hoja) (165, 169) (Mapa.nodo 0 Mapa.hoja (166, 170) Mapa.hoja)) (166, 171) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (169, 172) Mapa.hoja) (171, 174) Mapa.hoja)) (172, 178) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (173, 174) Mapa.hoja) (173, 176) (Mapa.nodo 0 Mapa.hoja (173, 179) Mapa.hoja)) (174, 181) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (175, 178) Mapa.hoja) (175, 179) Mapa.hoja))))
          (176, 180)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (177, 181) Mapa.hoja) (177, 182) (Mapa.nodo 0 Mapa.hoja (180, 183) Mapa.hoja)) (182, 185) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 189) Mapa.hoja) (184, 185) Mapa.hoja)) (184, 187) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (184, 190) Mapa.hoja) (185, 192) (Mapa.nodo 0 Mapa.hoja (186, 189) Mapa.hoja)) (186, 190) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (187, 191) Mapa.hoja) (188, 192) Mapa.hoja)))
            (188, 193)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (191, 194) Mapa.hoja) (193, 196) (Mapa.nodo 0 Mapa.hoja (194, 200) Mapa.hoja)) (195, 196) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (195, 198) Mapa.hoja) (195, 201) Mapa.hoja)) (196, 203) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (197, 200) Mapa.hoja) (197, 201) Mapa.hoja) (198, 202) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (199, 203) Mapa.hoja) (199, 204) Mapa.hoja)))))))
    (202, 205)
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (204, 207) Mapa.hoja) (205, 211) (Mapa.nodo 0 Mapa.hoja (206, 207) Mapa.hoja)) (206, 209) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (206, 212) Mapa.hoja) (207, 214) Mapa.hoja)) (208, 211) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (208, 212) Mapa.hoja) (209, 213) (Mapa.nodo 0 Mapa.hoja (210, 214) Mapa.hoja)) (210, 215) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (213, 216) Mapa.hoja) (215, 218) Mapa.hoja)))
            (216, 222)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (217, 218) Mapa.hoja) (217, 220) (Mapa.nodo 0 Mapa.hoja (217, 223) Mapa.hoja)) (218, 225) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (219, 222) Mapa.hoja) (219, 223) Mapa.hoja)) (220, 224) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (221, 225) Mapa.hoja) (221, 226) (Mapa.nodo 0 Mapa.hoja (224, 227) Mapa.hoja)) (226, 229) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (227, 233) Mapa.hoja) (228, 229) Mapa.hoja))))
          (228, 231)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (228, 234) Mapa.hoja) (229, 236) (Mapa.nodo 0 Mapa.hoja (230, 233) Mapa.hoja)) (230, 234) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (231, 235) Mapa.hoja) (232, 236) Mapa.hoja)) (232, 237) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (235, 238) Mapa.hoja) (237, 240) (Mapa.nodo 0 Mapa.hoja (238, 244) Mapa.hoja)) (239, 240) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (239, 242) Mapa.hoja) (239, 245) Mapa.hoja)))
            (240, 247)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (241, 244) Mapa.hoja) (241, 245) (Mapa.nodo 0 Mapa.hoja (242, 246) Mapa.hoja)) (243, 247) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (243, 248) Mapa.hoja) (246, 249) Mapa.hoja)) (248, 251) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (249, 255) Mapa.hoja) (250, 251) (Mapa.nodo 0 Mapa.hoja (250, 253) Mapa.hoja)) (250, 256) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (251, 258) Mapa.hoja) (252, 255) Mapa.hoja)))))
        (252, 256)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (253, 257) Mapa.hoja) (254, 258) (Mapa.nodo 0 Mapa.hoja (254, 259) Mapa.hoja)) (257, 260) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (259, 262) Mapa.hoja) (260, 266) Mapa.hoja)) (261, 262) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (261, 264) Mapa.hoja) (261, 267) (Mapa.nodo 0 Mapa.hoja (262, 269) Mapa.hoja)) (263, 266) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (263, 267) Mapa.hoja) (264, 268) Mapa.hoja)))
            (265, 269)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (265, 271) Mapa.hoja) (268, 275) (Mapa.nodo 0 Mapa.hoja (270, 271) Mapa.hoja)) (270, 278) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (271, 277) Mapa.hoja) (272, 273) Mapa.hoja)) (272, 279) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (273, 284) Mapa.hoja) (274, 275) (Mapa.nodo 0 Mapa.hoja (274, 281) Mapa.hoja)) (275, 287) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (276, 277) Mapa.hoja) (276, 288) Mapa.hoja))))
          (278, 289)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (279, 283) Mapa.hoja) (279, 290) (Mapa.nodo 0 Mapa.hoja (280, 284) Mapa.hoja)) (280, 291) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (281, 286) Mapa.hoja) (281, 292) Mapa.hoja)) (282, 287) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (282, 288) Mapa.hoja) (283, 297) (Mapa.nodo 0 Mapa.hoja (285, 291) Mapa.hoja)) (285, 300) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (286, 302) Mapa.hoja) (288, 293) Mapa.hoja)))
            (289, 294)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (290, 296) Mapa.hoja) (291, 299) (Mapa.nodo 0 Mapa.hoja (292, 301) Mapa.hoja)) (293, 304) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (294, 306) Mapa.hoja) (295, 296) Mapa.hoja)) (295, 313) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (297, 315) Mapa.hoja) (298, 299) (Mapa.nodo 0 Mapa.hoja (298, 316) Mapa.hoja)) (300, 301) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (300, 317) Mapa.hoja) (302, 319) Mapa.hoja))))))
      (303, 304)
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (303, 320) Mapa.hoja) (304, 305) (Mapa.nodo 0 Mapa.hoja (304, 310) Mapa.hoja)) (305, 322) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (306, 307) Mapa.hoja) (306, 311) Mapa.hoja)) (307, 324) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (308, 315) Mapa.hoja) (308, 316) (Mapa.nodo 0 Mapa.hoja (309, 319) Mapa.hoja)) (309, 320) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (310, 321) Mapa.hoja) (311, 322) Mapa.hoja)))
            (311, 323)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (312, 324) Mapa.hoja) (312, 331) (Mapa.nodo 0 Mapa.hoja (313, 326) Mapa.hoja)) (314, 326) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (314, 332) Mapa.hoja) (315, 327) Mapa.hoja)) (316, 328) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (316, 334) Mapa.hoja) (317, 329) (Mapa.nodo 0 Mapa.hoja (318, 329) Mapa.hoja)) (318, 337) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (319, 330) Mapa.hoja) (321, 340) Mapa.hoja))))
          (323, 342)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (325, 331) Mapa.hoja) (325, 345) (Mapa.nodo 0 Mapa.hoja (327, 333) Mapa.hoja)) (328, 335) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (329, 346) Mapa.hoja) (330, 338) Mapa.hoja)) (331, 344) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (332, 333) Mapa.hoja) (332, 351) (Mapa.nodo 0 Mapa.hoja (334, 353) Mapa.hoja)) (335, 336) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (336, 354) Mapa.hoja) (337, 338) Mapa.hoja)))
            (338, 339)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (338, 347) Mapa.hoja) (339, 357) (Mapa.nodo 0 Mapa.hoja (340, 358) Mapa.hoja)) (341, 342) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (341, 349) Mapa.hoja) (342, 360) Mapa.hoja)) (343, 344) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (343, 361) Mapa.hoja) (345, 362) (Mapa.nodo 0 Mapa.hoja (346, 354) Mapa.hoja)) (346, 355) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (347, 356) Mapa.hoja) (348, 357) Mapa.hoja)))))
        (348, 358)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (349, 359) Mapa.hoja) (350, 360) (Mapa.nodo 0 Mapa.hoja (350, 361) Mapa.hoja)) (351, 363) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (352, 363) Mapa.hoja) (352, 369) Mapa.hoja)) (353, 364) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (354, 365) Mapa.hoja) (355, 373) (Mapa.nodo 0 Mapa.hoja (356, 375) Mapa.hoja)) (358, 366) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (359, 366) Mapa.hoja) (359, 378) Mapa.hoja)))
            (361, 367)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (361, 380) Mapa.hoja) (362, 368) (Mapa.nodo 0 Mapa.hoja (363, 383) Mapa.hoja)) (364, 370) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (365, 372) Mapa.hoja) (366, 377) Mapa.hoja)) (367, 381) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (368, 389) Mapa.hoja) (369, 370) (Mapa.nodo 0 Mapa.hoja (370, 384) Mapa.hoja)) (371, 372) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (371, 391) Mapa.hoja) (373, 393) Mapa.hoja))))
          (374, 375)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (374, 385) Mapa.hoja) (375, 395) (Mapa.nodo 0 Mapa.hoja (376, 377) Mapa.hoja)) (376, 396) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (378, 397) Mapa.hoja) (379, 380) Mapa.hoja)) (379, 387) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (381, 382) Mapa.hoja) (381, 388) (Mapa.nodo 0 Mapa.hoja (382, 400) Mapa.hoja)) (383, 390) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (384, 391) Mapa.hoja) (385, 393) Mapa.hoja)))
            (385, 394)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (386, 395) Mapa.hoja) (386, 396) (Mapa.nodo 0 Mapa.hoja (387, 398) Mapa.hoja)) (388, 399) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (389, 400) Mapa.hoja) (389, 401) Mapa.hoja)) (390, 407) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (391, 402) Mapa.hoja) (391, 409) Mapa.hoja) (392, 402) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (392, 410) Mapa.hoja) (393, 403) Mapa.hoja))))))))
  (394, 412)
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (396, 404) Mapa.hoja) (397, 405) (Mapa.nodo 0 Mapa.hoja (398, 405) Mapa.hoja)) (398, 416) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (399, 418) Mapa.hoja) (401, 420) Mapa.hoja)) (403, 411) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (404, 414) Mapa.hoja) (405, 427) (Mapa.nodo 0 Mapa.hoja (406, 407) Mapa.hoja)) (406, 423) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (407, 433) Mapa.hoja) (408, 409) Mapa.hoja)))
            (408, 424)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (410, 411) Mapa.hoja) (410, 435) (Mapa.nodo 0 Mapa.hoja (412, 437) Mapa.hoja)) (413, 414) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (413, 438) Mapa.hoja) (414, 415) Mapa.hoja)) (414, 426) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (415, 440) Mapa.hoja) (416, 417) (Mapa.nodo 0 Mapa.hoja (417, 428) Mapa.hoja)) (418, 442) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (419, 420) Mapa.hoja) (419, 429) Mapa.hoja))))
          (420, 444)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (421, 422) Mapa.hoja) (421, 430) (Mapa.nodo 0 Mapa.hoja (422, 446) Mapa.hoja)) (423, 432) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (423, 448) Mapa.hoja) (424, 433) Mapa.hoja)) (424, 449) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (425, 437) Mapa.hoja) (425, 438) (Mapa.nodo 0 Mapa.hoja (426, 439) Mapa.hoja)) (427, 440) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (427, 441) Mapa.hoja) (428, 442) Mapa.hoja)))
            (429, 443)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (430, 444) Mapa.hoja) (430, 445) (Mapa.nodo 0 Mapa.hoja (431, 446) Mapa.hoja)) (431, 453) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (432, 456) Mapa.hoja) (434, 449) Mapa.hoja)) (434, 459) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (435, 450) Mapa.hoja) (436, 450) (Mapa.nodo 0 Mapa.hoja (436, 461) Mapa.hoja)) (437, 451) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (439, 464) Mapa.hoja) (441, 466) Mapa.hoja)))))
        (442, 452)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (442, 468) Mapa.hoja) (443, 452) (Mapa.nodo 0 Mapa.hoja (443, 469) Mapa.hoja)) (445, 471) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (447, 453) Mapa.hoja) (447, 474) Mapa.hoja)) (448, 455) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (449, 458) Mapa.hoja) (450, 460) (Mapa.nodo 0 Mapa.hoja (451, 462) Mapa.hoja)) (453, 473) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (454, 455) Mapa.hoja) (454, 484) Mapa.hoja)))
            (456, 486)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (457, 458) Mapa.hoja) (457, 487) (Mapa.nodo 0 Mapa.hoja (458, 476) Mapa.hoja)) (459, 460) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (460, 477) Mapa.hoja) (461, 462) Mapa.hoja)) (462, 463) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (462, 478) Mapa.hoja) (463, 491) (Mapa.nodo 0 Mapa.hoja (464, 492) Mapa.hoja)) (465, 466) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (465, 480) Mapa.hoja) (466, 494) Mapa.hoja))))
          (467, 468)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (467, 481) Mapa.hoja) (469, 496) (Mapa.nodo 0 Mapa.hoja (470, 471) Mapa.hoja)) (470, 482) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (471, 498) Mapa.hoja) (472, 473) Mapa.hoja)) (472, 499) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (474, 500) Mapa.hoja) (475, 486) (Mapa.nodo 0 Mapa.hoja (475, 487) Mapa.hoja)) (476, 488) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (477, 489) Mapa.hoja) (478, 490) Mapa.hoja)))
            (479, 491)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (479, 492) Mapa.hoja) (480, 493) (Mapa.nodo 0 Mapa.hoja (480, 503) Mapa.hoja)) (481, 494) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (481, 504) Mapa.hoja) (482, 497) Mapa.hoja)) (483, 498) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (483, 499) Mapa.hoja) (484, 501) (Mapa.nodo 0 Mapa.hoja (485, 501) Mapa.hoja)) (485, 508) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (486, 502) Mapa.hoja) (486, 510) Mapa.hoja))))))
      (488, 512)
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (489, 514) Mapa.hoja) (490, 516) (Mapa.nodo 0 Mapa.hoja (492, 503) Mapa.hoja)) (493, 519) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (495, 504) Mapa.hoja) (495, 522) Mapa.hoja)) (496, 505) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (497, 505) Mapa.hoja) (497, 524) (Mapa.nodo 0 Mapa.hoja (499, 506) Mapa.hoja)) (499, 526) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (500, 507) Mapa.hoja) (501, 529) Mapa.hoja)))
            (502, 509)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (503, 518) Mapa.hoja) (504, 521) (Mapa.nodo 0 Mapa.hoja (505, 523) Mapa.hoja)) (506, 527) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (507, 538) Mapa.hoja) (508, 509) Mapa.hoja)) (509, 530) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (510, 511) Mapa.hoja) (511, 531) (Mapa.nodo 0 Mapa.hoja (512, 542) Mapa.hoja)) (513, 514) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (513, 532) Mapa.hoja) (514, 543) Mapa.hoja))))
          (515, 516)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (515, 533) Mapa.hoja) (516, 545) (Mapa.nodo 0 Mapa.hoja (517, 518) Mapa.hoja)) (517, 546) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (519, 548) Mapa.hoja) (520, 521) Mapa.hoja)) (520, 549) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (522, 523) Mapa.hoja) (522, 550) (Mapa.nodo 0 Mapa.hoja (524, 551) Mapa.hoja)) (525, 526) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (525, 536) Mapa.hoja) (527, 528) Mapa.hoja)))
            (527, 537)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (528, 554) Mapa.hoja) (529, 539) (Mapa.nodo 0 Mapa.hoja (530, 540) Mapa.hoja)) (531, 541) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (532, 542) Mapa.hoja) (533, 543) Mapa.hoja)) (533, 544) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (534, 545) Mapa.hoja) (534, 546) (Mapa.nodo 0 Mapa.hoja (535, 548) Mapa.hoja)) (535, 549) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (536, 552) Mapa.hoja) (537, 553) Mapa.hoja)))))
        (538, 554)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (538, 555) Mapa.hoja) (539, 562) (Mapa.nodo 0 Mapa.hoja (540, 564) Mapa.hoja)) (541, 556) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (541, 566) Mapa.hoja) (542, 556) Mapa.hoja)) (542, 567) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (544, 569) Mapa.hoja) (546, 557) (Mapa.nodo 0 Mapa.hoja (547, 557) Mapa.hoja)) (547, 572) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (548, 558) Mapa.hoja) (548, 574) Mapa.hoja)))
            (549, 559)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (550, 560) Mapa.hoja) (551, 561) (Mapa.nodo 0 Mapa.hoja (552, 561) Mapa.hoja)) (552, 579) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (553, 581) Mapa.hoja) (555, 583) Mapa.hoja)) (557, 571) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (558, 573) Mapa.hoja) (559, 575) (Mapa.nodo 0 Mapa.hoja (560, 577) Mapa.hoja)) (561, 589) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (562, 592) Mapa.hoja) (563, 564) Mapa.hoja))))
          (563, 584)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (564, 594) Mapa.hoja) (565, 566) (Mapa.nodo 0 Mapa.hoja (565, 585) Mapa.hoja)) (567, 596) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (568, 569) Mapa.hoja) (568, 586) Mapa.hoja)) (569, 598) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (570, 571) Mapa.hoja) (570, 599) (Mapa.nodo 0 Mapa.hoja (572, 573) Mapa.hoja)) (572, 600) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (574, 601) Mapa.hoja) (575, 576) Mapa.hoja)))
            (576, 603)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (577, 578) Mapa.hoja) (577, 588) (Mapa.nodo 0 Mapa.hoja (578, 604) Mapa.hoja)) (579, 580) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (580, 590) Mapa.hoja) (581, 606) Mapa.hoja)) (582, 583) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (582, 591) Mapa.hoja) (584, 592) Mapa.hoja) (584, 593) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (585, 594) Mapa.hoja) (585, 608) Mapa.hoja)))))))
    (586, 597)
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (587, 598) Mapa.hoja) (587, 599) (Mapa.nodo 0 Mapa.hoja (588, 603) Mapa.hoja)) (589, 604) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (589, 605) Mapa.hoja) (590, 606) Mapa.hoja)) (591, 614) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (592, 607) Mapa.hoja) (593, 617) (Mapa.nodo 0 Mapa.hoja (595, 608) Mapa.hoja)) (595, 620) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (596, 609) Mapa.hoja) (597, 609) Mapa.hoja)))
            (597, 622)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (599, 610) Mapa.hoja) (599, 624) (Mapa.nodo 0 Mapa.hoja (600, 611) Mapa.hoja)) (601, 612) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (602, 613) Mapa.hoja) (602, 630) Mapa.hoja)) (603, 613) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (603, 631) Mapa.hoja) (605, 633) (Mapa.nodo 0 Mapa.hoja (606, 614) Mapa.hoja)) (606, 635) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (607, 616) Mapa.hoja) (608, 619) Mapa.hoja))))
          (609, 621)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (610, 625) Mapa.hoja) (611, 627) (Mapa.nodo 0 Mapa.hoja (612, 629) Mapa.hoja)) (615, 616) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (615, 643) Mapa.hoja) (617, 645) Mapa.hoja)) (618, 619) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (618, 646) Mapa.hoja) (620, 621) (Mapa.nodo 0 Mapa.hoja (620, 647) Mapa.hoja)) (622, 648) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (623, 624) Mapa.hoja) (623, 637) Mapa.hoja)))
            (625, 626)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (625, 638) Mapa.hoja) (626, 651) (Mapa.nodo 0 Mapa.hoja (627, 628) Mapa.hoja)) (627, 639) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (628, 653) Mapa.hoja) (629, 630) Mapa.hoja)) (629, 640) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (631, 655) Mapa.hoja) (632, 633) (Mapa.nodo 0 Mapa.hoja (632, 641) Mapa.hoja)) (633, 656) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (634, 635) Mapa.hoja) (634, 642) Mapa.hoja)))))
        (636, 645)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (636, 646) Mapa.hoja) (637, 649) (Mapa.nodo 0 Mapa.hoja (638, 650) Mapa.hoja)) (639, 651) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (639, 652) Mapa.hoja) (640, 653) Mapa.hoja)) (640, 662) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (641, 663) Mapa.hoja) (642, 656) (Mapa.nodo 0 Mapa.hoja (643, 657) Mapa.hoja)) (644, 657) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (644, 664) Mapa.hoja) (645, 658) Mapa.hoja)))
            (646, 659)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (646, 666) Mapa.hoja) (647, 660) (Mapa.nodo 0 Mapa.hoja (648, 661) Mapa.hoja)) (649, 661) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (649, 671) Mapa.hoja) (650, 673) Mapa.hoja)) (652, 675) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (654, 662) Mapa.hoja) (654, 676) (Mapa.nodo 0 Mapa.hoja (655, 663) Mapa.hoja)) (658, 665) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (659, 667) Mapa.hoja) (660, 669) Mapa.hoja))))
          (661, 679)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (663, 677) Mapa.hoja) (664, 665) (Mapa.nodo 0 Mapa.hoja (664, 682) Mapa.hoja)) (666, 684) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (667, 668) Mapa.hoja) (668, 685) Mapa.hoja)) (669, 670) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (669, 678) Mapa.hoja) (670, 686) (Mapa.nodo 0 Mapa.hoja (671, 672) Mapa.hoja)) (672, 680) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (673, 688) Mapa.hoja) (674, 675) Mapa.hoja)))
            (674, 681)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (676, 677) Mapa.hoja) (678, 685) (Mapa.nodo 0 Mapa.hoja (679, 686) Mapa.hoja)) (679, 687) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (680, 688) Mapa.hoja) (681, 692) Mapa.hoja)) (682, 689) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (683, 689) Mapa.hoja) (683, 693) (Mapa.nodo 0 Mapa.hoja (684, 690) Mapa.hoja)) (685, 691) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (685, 697) Mapa.hoja) (687, 699) Mapa.hoja))))))
      (688, 692)
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (688, 701) Mapa.hoja) (689, 702) (Mapa.nodo 0 Mapa.hoja (690, 694) Mapa.hoja)) (691, 696) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (693, 694) Mapa.hoja) (694, 703) Mapa.hoja)) (695, 696) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (695, 708) Mapa.hoja) (697, 710) (Mapa.nodo 0 Mapa.hoja (698, 699) Mapa.hoja)) (698, 705) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (699, 711) Mapa.hoja) (700, 701) Mapa.hoja)))
            (700, 706)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (702, 707) Mapa.hoja) (703, 708) (Mapa.nodo 0 Mapa.hoja (704, 709) Mapa.hoja)) (704, 710) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (705, 713) Mapa.hoja) (706, 711) Mapa.hoja)) (707, 715) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (708, 712) Mapa.hoja) (708, 717) (Mapa.nodo 0 Mapa.hoja (709, 712) Mapa.hoja)) (709, 718) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (710, 713) Mapa.hoja) (713, 719) Mapa.hoja))))
          (714, 715)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (714, 721) Mapa.hoja) (715, 724) (Mapa.nodo 0 Mapa.hoja (716, 717) Mapa.hoja)) (716, 722) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (718, 726) Mapa.hoja) (719, 720) Mapa.hoja)) (720, 728) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (721, 723) Mapa.hoja) (721, 729) (Mapa.nodo 0 Mapa.hoja (722, 724) Mapa.hoja)) (722, 730) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (723, 735) Mapa.hoja) (725, 730) Mapa.hoja)))
            (725, 738)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (726, 731) Mapa.hoja) (727, 732) (Mapa.nodo 0 Mapa.hoja (727, 740) Mapa.hoja)) (728, 732) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (729, 734) Mapa.hoja) (730, 737) Mapa.hoja)) (731, 739) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (733, 734) Mapa.hoja) (733, 744) (Mapa.nodo 0 Mapa.hoja (735, 746) Mapa.hoja)) (736, 737) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (736, 747) Mapa.hoja) (737, 742) Mapa.hoja)))))
        (738, 739)
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (739, 740) Mapa.hoja) (739, 743) (Mapa.nodo 0 Mapa.hoja (741, 746) Mapa.hoja)) (741, 747) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (742, 748) Mapa.hoja) (743, 749) Mapa.hoja)) (744, 750) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (745, 750) Mapa.hoja) (745, 752) (Mapa.nodo 0 Mapa.hoja (746, 751) Mapa.hoja)) (746, 754) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (748, 756) Mapa.hoja) (749, 758) Mapa.hoja)))
            (750, 759)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (751, 753) Mapa.hoja) (752, 753) (Mapa.nodo 0 Mapa.hoja (753, 760) Mapa.hoja)) (754, 755) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (755, 761) Mapa.hoja) (756, 767) Mapa.hoja)) (757, 758) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (757, 762) Mapa.hoja) (758, 768) (Mapa.nodo 0 Mapa.hoja (759, 764) Mapa.hoja)) (760, 765) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (761, 766) Mapa.hoja) (762, 767) Mapa.hoja))))
          (763, 768)
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (763, 769) Mapa.hoja) (764, 771) (Mapa.nodo 0 Mapa.hoja (765, 773) Mapa.hoja)) (766, 770) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (766, 775) Mapa.hoja) (767, 770) Mapa.hoja)) (767, 776) (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (769, 778) Mapa.hoja) (771, 782) (Mapa.nodo 0 Mapa.hoja (772, 773) Mapa.hoja)) (772, 779) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (773, 783) Mapa.hoja) (774, 775) Mapa.hoja)))
            (774, 780)
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (776, 785) Mapa.hoja) (777, 778) (Mapa.nodo 0 Mapa.hoja (777, 781) Mapa.hoja)) (779, 782) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (780, 783) Mapa.hoja) (780, 786) Mapa.hoja)) (781, 787) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (784, 786) Mapa.hoja) (784, 788) Mapa.hoja) (785, 787) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (787, 789) Mapa.hoja) (788, 789) Mapa.hoja)))))))))

/-- Las 101 caras: listas ciclicas de indices de arista (subdivididas). -/
def caras : List (List Nat) := [
  [334, 324, 319, 314, 313, 303, 301, 302, 311, 318, 333, 344, 345, 335],
  [421, 410, 401, 390, 389, 378, 376, 377, 388, 400, 420, 433, 434, 422],
  [379, 401, 402, 391, 381, 380, 362, 348, 347, 338, 336, 337, 346, 361],
  [376, 368, 360, 344, 345, 335, 334, 337, 346, 361, 379, 390, 389, 378],
  [359, 358, 367, 387, 399, 417, 431, 419, 418, 400, 388, 377, 375],
  [318, 311, 312, 323, 331, 332, 357, 358, 359, 375, 368, 360, 333],
  [356, 343, 342, 354, 365, 370, 371, 394, 395, 396, 413, 408, 397, 372],
  [399, 387, 386, 398, 409, 415, 416, 440, 442, 443, 460, 452, 444, 417],
  [374, 386, 367, 357, 332, 317, 316, 322, 329, 330, 355, 366, 373],
  [416, 430, 414, 408, 397, 372, 356, 355, 366, 373, 374, 398, 409, 415],
  [458, 459, 480, 493, 494, 519, 510, 495, 461, 443, 442, 440, 441],
  [396, 395, 407, 429, 439, 457, 479, 459, 458, 441, 430, 414, 413],
  [556, 555, 571, 578, 602, 616, 642, 666, 644, 643, 618, 603, 580, 579],
  [494, 493, 509, 518, 540, 557, 581, 604, 583, 582, 558, 541, 520, 519],
  [516, 509, 480, 479, 457, 455, 456, 477, 492, 515, 538, 539, 517],
  [581, 619, 617, 603, 580, 579, 556, 538, 539, 517, 516, 518, 540, 557],
  [554, 553, 570, 601, 615, 639, 664, 641, 640, 616, 602, 578, 577],
  [492, 477, 478, 508, 513, 514, 552, 553, 554, 577, 571, 555, 515],
  [304, 297, 293, 292, 288, 285, 286, 291, 294, 303, 313, 314, 305],
  [338, 347, 340, 325, 320, 306, 296, 295, 297, 304, 305, 319, 324, 336],
  [315, 307, 308, 321, 326, 327, 351, 352, 353, 370, 365, 354, 328],
  [329, 322, 310, 309, 300, 298, 299, 307, 315, 328, 342, 343, 330],
  [497, 496, 510, 520, 541, 558, 584, 605, 586, 585, 559, 542, 523, 521],
  [445, 432, 431, 444, 452, 460, 461, 495, 496, 497, 521, 511, 498, 462],
  [463, 453, 446, 434, 433, 420, 418, 419, 432, 445, 462, 481, 482, 464],
  [588, 572, 560, 544, 543, 524, 522, 523, 542, 559, 587, 607, 608, 589],
  [525, 560, 546, 527, 526, 500, 485, 484, 467, 465, 466, 483, 499],
  [522, 511, 498, 481, 482, 464, 463, 466, 483, 499, 525, 544, 543, 524],
  [561, 545, 546, 572, 588, 589, 622, 623, 624, 651, 635, 625, 590],
  [591, 573, 548, 547, 528, 526, 527, 545, 561, 590, 609, 610, 592],
  [655, 671, 657, 637, 628, 594, 563, 562, 573, 591, 592, 627, 636, 654],
  [715, 730, 717, 699, 686, 653, 626, 625, 635, 651, 652, 685, 698, 713],
  [716, 717, 731, 746, 747, 767, 753, 748, 718, 690, 689, 687, 688],
  [626, 609, 610, 627, 636, 654, 655, 689, 687, 688, 716, 699, 686, 653],
  [658, 672, 638, 629, 595, 566, 565, 574, 593, 594, 628, 637, 656],
  [718, 748, 732, 720, 719, 691, 673, 672, 658, 656, 657, 671, 690],
  [661, 692, 675, 663, 662, 633, 614, 613, 600, 598, 599, 612, 632],
  [595, 629, 630, 611, 597, 596, 568, 551, 550, 534, 532, 533, 549, 566],
  [631, 630, 638, 673, 691, 721, 733, 723, 722, 693, 674, 660, 659],
  [568, 567, 575, 599, 612, 632, 661, 674, 660, 659, 631, 611, 597, 596],
  [535, 512, 491, 490, 476, 474, 475, 489, 505, 534, 550, 551, 536],
  [600, 613, 576, 569, 537, 507, 506, 512, 535, 536, 567, 575, 598],
  [531, 564, 565, 549, 533, 532, 505, 489, 488, 473, 471, 472, 487, 504],
  [529, 530, 548, 562, 563, 593, 574, 564, 531, 504, 503, 501, 502],
  [470, 501, 503, 487, 472, 471, 451, 438, 437, 428, 426, 427, 436, 450],
  [423, 447, 448, 435, 425, 424, 405, 393, 392, 382, 380, 381, 391, 403],
  [449, 448, 454, 485, 500, 528, 547, 530, 529, 502, 486, 469, 468],
  [405, 404, 411, 427, 436, 450, 470, 486, 469, 468, 449, 435, 425, 424],
  [649, 634, 622, 608, 607, 587, 585, 586, 606, 621, 648, 669, 670, 650],
  [712, 728, 714, 698, 685, 652, 624, 623, 634, 649, 650, 683, 697, 710],
  [764, 780, 772, 766, 765, 745, 729, 728, 712, 710, 711, 727, 744],
  [707, 741, 742, 726, 709, 708, 684, 670, 669, 648, 646, 647, 668, 682],
  [743, 742, 752, 770, 779, 792, 800, 794, 793, 781, 771, 763, 762],
  [684, 683, 697, 711, 727, 744, 764, 771, 763, 762, 743, 726, 709, 708],
  [761, 769, 752, 741, 707, 682, 681, 696, 705, 706, 740, 751, 759],
  [789, 806, 799, 791, 790, 779, 770, 769, 761, 759, 760, 768, 778],
  [739, 725, 724, 737, 749, 754, 755, 773, 774, 775, 785, 783, 776, 756],
  [805, 797, 798, 806, 807, 814, 815, 826, 824, 825, 837, 829, 823, 813],
  [758, 768, 760, 751, 740, 706, 679, 678, 695, 703, 704, 738, 750, 757],
  [788, 796, 786, 783, 776, 756, 739, 738, 750, 757, 758, 777, 784, 787],
  [677, 665, 664, 676, 694, 700, 701, 734, 735, 736, 754, 749, 737, 702],
  [703, 695, 667, 666, 642, 640, 641, 665, 677, 702, 724, 725, 704],
  [811, 812, 819, 821, 822, 836, 829, 823, 813, 805, 804, 802, 803],
  [775, 774, 782, 795, 801, 810, 818, 812, 811, 803, 796, 786, 785],
  [847, 846, 851, 853, 861, 867, 876, 883, 878, 877, 869, 862, 855, 854],
  [822, 821, 828, 835, 841, 848, 856, 863, 858, 857, 849, 842, 838, 836],
  [833, 828, 819, 818, 810, 808, 809, 816, 820, 832, 839, 840, 834],
  [856, 870, 868, 862, 855, 854, 847, 839, 840, 834, 833, 835, 841, 848],
  [845, 844, 850, 860, 866, 873, 882, 875, 874, 867, 861, 853, 852],
  [820, 816, 817, 827, 830, 831, 843, 844, 845, 852, 851, 846, 832],
  [879, 888, 885, 881, 880, 872, 865, 864, 859, 857, 858, 863, 871],
  [877, 878, 884, 886, 887, 890, 889, 888, 879, 871, 870, 868, 869],
  [383, 369, 350, 349, 341, 339, 340, 348, 362, 382, 392, 393, 384],
  [428, 437, 412, 406, 385, 364, 363, 369, 383, 384, 404, 411, 426],
  [467, 484, 454, 447, 423, 403, 402, 410, 421, 422, 446, 453, 465],
  [645, 680, 681, 668, 647, 646, 621, 606, 605, 584, 582, 583, 604, 620],
  [643, 644, 667, 678, 679, 705, 696, 680, 645, 620, 619, 617, 618],
  [285, 283, 281, 280, 276, 273, 274, 279, 282, 284, 289, 290, 287],
  [273, 271, 269, 268, 264, 261, 262, 267, 270, 272, 277, 278, 275],
  [261, 259, 257, 256, 252, 249, 250, 255, 258, 260, 265, 266, 263],
  [249, 247, 245, 244, 240, 237, 238, 243, 246, 248, 253, 254, 251],
  [237, 235, 233, 232, 228, 225, 226, 231, 234, 236, 241, 242, 239],
  [225, 223, 221, 220, 216, 213, 214, 219, 222, 224, 229, 230, 227],
  [213, 211, 209, 208, 204, 201, 202, 207, 210, 212, 217, 218, 215],
  [201, 199, 197, 196, 192, 189, 190, 195, 198, 200, 205, 206, 203],
  [189, 187, 185, 184, 180, 177, 178, 183, 186, 188, 193, 194, 191],
  [177, 175, 173, 172, 168, 165, 166, 171, 174, 176, 181, 182, 179],
  [165, 163, 161, 160, 156, 153, 154, 159, 162, 164, 169, 170, 167],
  [153, 151, 149, 148, 144, 141, 142, 147, 150, 152, 157, 158, 155],
  [141, 139, 137, 136, 132, 129, 130, 135, 138, 140, 145, 146, 143],
  [129, 127, 125, 124, 120, 117, 118, 123, 126, 128, 133, 134, 131],
  [117, 115, 113, 112, 108, 105, 106, 111, 114, 116, 121, 122, 119],
  [105, 103, 101, 100, 96, 93, 94, 99, 102, 104, 109, 110, 107],
  [93, 91, 89, 88, 84, 81, 82, 87, 90, 92, 97, 98, 95],
  [81, 79, 77, 76, 72, 69, 70, 75, 78, 80, 85, 86, 83],
  [69, 67, 65, 64, 60, 57, 58, 63, 66, 68, 73, 74, 71],
  [57, 55, 53, 52, 48, 45, 46, 51, 54, 56, 61, 62, 59],
  [45, 43, 41, 40, 36, 33, 34, 39, 42, 44, 49, 50, 47],
  [33, 31, 29, 28, 24, 21, 22, 27, 30, 32, 37, 38, 35],
  [21, 19, 17, 16, 12, 9, 10, 15, 18, 20, 25, 26, 23],
  [9, 7, 5, 4, 2, 0, 1, 3, 6, 8, 13, 14, 11]]

/-- Tabla de ceros de tamanio `E`: semilla del recuento y del marcado. -/
def cerosMapa : Mapa Nat := (Mapa.nodo 445
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))
      0
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))))
    0
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))
      0
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))))
  0
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))
      0
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))))
    0
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))
      0
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))))))

/-- Cuantas caras usan cada arista (tabla literal, la produce el generador). -/
def incidenciasMapa : Mapa Nat := (Mapa.nodo 445
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))
        1
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))))
      1
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)))))
        1
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))))
    1
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))
        1
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))))
      2
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))))
        2
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))))))
  2
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))))
        2
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))))
      2
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))))
        2
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))))))
    2
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))
        2
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          2
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja))))))
      1
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)))))
        2
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja)) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 2 Mapa.hoja)) 2 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 2 Mapa.hoja)))
            2
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 2 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))))))

/-- Marca de frontera: 1 en cada arista recorrida por los ciclos. -/
def marcaMapa : Mapa Nat := (Mapa.nodo 445
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))
        1
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))))
      1
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)))))
        1
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))))
    1
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))
        1
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))
      0
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))))
  0
  (Mapa.nodo 222
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))))
      0
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))))
    0
    (Mapa.nodo 111
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          0
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja))))))
      1
      (Mapa.nodo 55
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)))))
        0
        (Mapa.nodo 27
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 Mapa.hoja)))
            1
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja))))
          1
          (Mapa.nodo 13
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja)) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 0 Mapa.hoja)) 0 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 0 Mapa.hoja)))
            0
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 0 Mapa.hoja) 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja)) 1 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)) 1 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja) 0 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja 1 Mapa.hoja) 1 Mapa.hoja)))))))))

/-- Fila del arbol BFS de cada vertice: `(padre, nivel, arista testigo)`. -/
def padreMapa : Mapa (Nat × Nat × Nat) := (Mapa.nodo 395
  (Mapa.nodo 197
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (0, 0, 0) Mapa.hoja) (0, 1, 0) (Mapa.nodo 0 Mapa.hoja (0, 1, 1) Mapa.hoja)) (5, 3, 4) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (2, 2, 3) Mapa.hoja) (1, 2, 2) Mapa.hoja)) (3, 4, 5) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (4, 3, 6) Mapa.hoja) (9, 6, 9) Mapa.hoja) (6, 5, 7) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (13, 5, 13) Mapa.hoja) (8, 7, 10) Mapa.hoja)))
            (16, 7, 16)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (7, 4, 8) Mapa.hoja) (10, 6, 14) Mapa.hoja) (11, 8, 15) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (9, 6, 12) Mapa.hoja) (12, 8, 17) Mapa.hoja)) (15, 9, 18) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (20, 10, 21) Mapa.hoja) (17, 9, 19) Mapa.hoja) (24, 11, 25) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (19, 11, 22) Mapa.hoja) (27, 11, 28) Mapa.hoja))))
          (18, 10, 20)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (19, 11, 23) Mapa.hoja) (22, 12, 27) (Mapa.nodo 0 Mapa.hoja (20, 10, 24) Mapa.hoja)) (23, 12, 29) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (26, 13, 30) Mapa.hoja) (31, 14, 33) Mapa.hoja)) (28, 13, 31) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (35, 15, 37) Mapa.hoja) (30, 15, 34) Mapa.hoja) (38, 15, 40) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (29, 14, 32) Mapa.hoja) (30, 15, 35) Mapa.hoja)))
            (33, 16, 39)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (31, 14, 36) Mapa.hoja) (34, 16, 41) Mapa.hoja) (37, 17, 42) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (42, 18, 45) Mapa.hoja) (39, 17, 43) Mapa.hoja)) (46, 19, 49) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (41, 19, 46) Mapa.hoja) (49, 19, 52) Mapa.hoja) (40, 18, 44) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (41, 19, 47) Mapa.hoja) (44, 20, 51) Mapa.hoja)))))
        (42, 18, 48)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (45, 20, 53) Mapa.hoja) (48, 21, 54) (Mapa.nodo 0 Mapa.hoja (53, 22, 57) Mapa.hoja)) (50, 21, 55) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (57, 23, 61) Mapa.hoja) (52, 23, 58) Mapa.hoja)) (60, 23, 64) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (51, 22, 56) Mapa.hoja) (52, 23, 59) Mapa.hoja) (55, 24, 63) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (53, 22, 60) Mapa.hoja) (56, 24, 65) Mapa.hoja)))
            (59, 25, 66)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (64, 26, 69) Mapa.hoja) (61, 25, 67) Mapa.hoja) (68, 27, 73) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 27, 70) Mapa.hoja) (71, 27, 76) Mapa.hoja)) (62, 26, 68) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (63, 27, 71) Mapa.hoja) (66, 28, 75) Mapa.hoja) (64, 26, 72) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (67, 28, 77) Mapa.hoja) (70, 29, 78) Mapa.hoja))))
          (75, 30, 81)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (72, 29, 79) Mapa.hoja) (79, 31, 85) Mapa.hoja) (74, 31, 82) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (82, 31, 88) Mapa.hoja) (73, 30, 80) Mapa.hoja)) (74, 31, 83) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (77, 32, 87) Mapa.hoja) (75, 30, 84) Mapa.hoja) (78, 32, 89) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (81, 33, 90) Mapa.hoja) (86, 34, 93) Mapa.hoja)))
            (83, 33, 91)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (90, 35, 97) Mapa.hoja) (85, 35, 94) Mapa.hoja) (93, 35, 100) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (84, 34, 92) Mapa.hoja) (85, 35, 95) Mapa.hoja)) (88, 36, 99) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (86, 34, 96) Mapa.hoja) (89, 36, 101) Mapa.hoja) (92, 37, 102) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (97, 38, 105) Mapa.hoja) (94, 37, 103) Mapa.hoja))))))
      (101, 39, 109)
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (96, 39, 106) Mapa.hoja) (104, 39, 112) (Mapa.nodo 0 Mapa.hoja (95, 38, 104) Mapa.hoja)) (96, 39, 107) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (99, 40, 111) Mapa.hoja) (97, 38, 108) Mapa.hoja)) (100, 40, 113) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (103, 41, 114) Mapa.hoja) (108, 42, 117) Mapa.hoja) (105, 41, 115) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (112, 43, 121) Mapa.hoja) (107, 43, 118) Mapa.hoja)))
            (115, 43, 124)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (106, 42, 116) Mapa.hoja) (107, 43, 119) Mapa.hoja) (110, 44, 123) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (108, 42, 120) Mapa.hoja) (111, 44, 125) Mapa.hoja)) (114, 45, 126) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (119, 46, 129) Mapa.hoja) (116, 45, 127) Mapa.hoja) (123, 47, 133) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (118, 47, 130) Mapa.hoja) (126, 47, 136) Mapa.hoja))))
          (117, 46, 128)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (118, 47, 131) Mapa.hoja) (121, 48, 135) (Mapa.nodo 0 Mapa.hoja (119, 46, 132) Mapa.hoja)) (122, 48, 137) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (125, 49, 138) Mapa.hoja) (130, 50, 141) Mapa.hoja)) (127, 49, 139) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (134, 51, 145) Mapa.hoja) (129, 51, 142) Mapa.hoja) (137, 51, 148) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (128, 50, 140) Mapa.hoja) (129, 51, 143) Mapa.hoja)))
            (132, 52, 147)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (130, 50, 144) Mapa.hoja) (133, 52, 149) Mapa.hoja) (136, 53, 150) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (141, 54, 153) Mapa.hoja) (138, 53, 151) Mapa.hoja)) (145, 55, 157) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (140, 55, 154) Mapa.hoja) (148, 55, 160) Mapa.hoja) (139, 54, 152) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (140, 55, 155) Mapa.hoja) (143, 56, 159) Mapa.hoja)))))
        (141, 54, 156)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (144, 56, 161) Mapa.hoja) (147, 57, 162) (Mapa.nodo 0 Mapa.hoja (152, 58, 165) Mapa.hoja)) (149, 57, 163) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (156, 59, 169) Mapa.hoja) (151, 59, 166) Mapa.hoja)) (159, 59, 172) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (150, 58, 164) Mapa.hoja) (151, 59, 167) Mapa.hoja) (154, 60, 171) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (152, 58, 168) Mapa.hoja) (155, 60, 173) Mapa.hoja)))
            (158, 61, 174)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (163, 62, 177) Mapa.hoja) (160, 61, 175) Mapa.hoja) (167, 63, 181) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 63, 178) Mapa.hoja) (170, 63, 184) Mapa.hoja)) (161, 62, 176) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (162, 63, 179) Mapa.hoja) (165, 64, 183) Mapa.hoja) (163, 62, 180) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (166, 64, 185) Mapa.hoja) (169, 65, 186) Mapa.hoja))))
          (174, 66, 189)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (171, 65, 187) Mapa.hoja) (178, 67, 193) Mapa.hoja) (173, 67, 190) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (181, 67, 196) Mapa.hoja) (172, 66, 188) Mapa.hoja)) (173, 67, 191) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (176, 68, 195) Mapa.hoja) (174, 66, 192) Mapa.hoja) (177, 68, 197) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (180, 69, 198) Mapa.hoja) (185, 70, 201) Mapa.hoja)))
            (182, 69, 199)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (189, 71, 205) Mapa.hoja) (184, 71, 202) Mapa.hoja) (192, 71, 208) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (183, 70, 200) Mapa.hoja) (184, 71, 203) Mapa.hoja)) (187, 72, 207) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (185, 70, 204) Mapa.hoja) (188, 72, 209) Mapa.hoja) (191, 73, 210) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (196, 74, 213) Mapa.hoja) (193, 73, 211) Mapa.hoja)))))))
    (200, 75, 217)
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (195, 75, 214) Mapa.hoja) (203, 75, 220) (Mapa.nodo 0 Mapa.hoja (194, 74, 212) Mapa.hoja)) (195, 75, 215) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (198, 76, 219) Mapa.hoja) (196, 74, 216) Mapa.hoja)) (199, 76, 221) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (202, 77, 222) Mapa.hoja) (207, 78, 225) Mapa.hoja) (204, 77, 223) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (211, 79, 229) Mapa.hoja) (206, 79, 226) Mapa.hoja)))
            (214, 79, 232)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (205, 78, 224) Mapa.hoja) (206, 79, 227) Mapa.hoja) (209, 80, 231) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (207, 78, 228) Mapa.hoja) (210, 80, 233) Mapa.hoja)) (213, 81, 234) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (218, 82, 237) Mapa.hoja) (215, 81, 235) Mapa.hoja) (222, 83, 241) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (217, 83, 238) Mapa.hoja) (225, 83, 244) Mapa.hoja))))
          (216, 82, 236)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (217, 83, 239) Mapa.hoja) (220, 84, 243) (Mapa.nodo 0 Mapa.hoja (218, 82, 240) Mapa.hoja)) (221, 84, 245) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (224, 85, 246) Mapa.hoja) (229, 86, 249) Mapa.hoja)) (226, 85, 247) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (233, 87, 253) Mapa.hoja) (228, 87, 250) Mapa.hoja) (236, 87, 256) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (227, 86, 248) Mapa.hoja) (228, 87, 251) Mapa.hoja)))
            (231, 88, 255)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (229, 86, 252) Mapa.hoja) (232, 88, 257) Mapa.hoja) (235, 89, 258) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (240, 90, 261) Mapa.hoja) (237, 89, 259) Mapa.hoja)) (244, 91, 265) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (239, 91, 262) Mapa.hoja) (247, 91, 268) Mapa.hoja) (238, 90, 260) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (239, 91, 263) Mapa.hoja) (242, 92, 267) Mapa.hoja)))))
        (240, 90, 264)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (243, 92, 269) Mapa.hoja) (246, 93, 270) (Mapa.nodo 0 Mapa.hoja (251, 94, 273) Mapa.hoja)) (248, 93, 271) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (255, 95, 277) Mapa.hoja) (250, 95, 274) Mapa.hoja)) (258, 95, 280) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (249, 94, 272) Mapa.hoja) (250, 95, 275) Mapa.hoja) (253, 96, 279) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (251, 94, 276) Mapa.hoja) (254, 96, 281) Mapa.hoja)))
            (257, 97, 282)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (262, 98, 285) Mapa.hoja) (259, 97, 283) Mapa.hoja) (266, 99, 289) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (261, 99, 286) Mapa.hoja) (269, 99, 292) Mapa.hoja)) (260, 98, 284) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (261, 99, 287) Mapa.hoja) (264, 100, 291) Mapa.hoja) (262, 98, 288) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (271, 101, 295) Mapa.hoja) (265, 100, 293) Mapa.hoja))))
          (273, 112, 298)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (284, 111, 300) Mapa.hoja) (275, 102, 301) Mapa.hoja) (268, 101, 294) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (277, 102, 304) Mapa.hoja) (271, 101, 297) Mapa.hoja)) (270, 102, 296) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (272, 113, 299) Mapa.hoja) (291, 109, 310) Mapa.hoja) (274, 103, 302) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (287, 103, 313) Mapa.hoja) (279, 114, 307) Mapa.hoja)))
            (280, 110, 309)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (300, 107, 317) Mapa.hoja) (281, 104, 311) Mapa.hoja) (275, 102, 303) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (276, 103, 305) Mapa.hoja) (278, 103, 306) Mapa.hoja)) (279, 114, 308) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (285, 108, 316) Mapa.hoja) (281, 104, 312) Mapa.hoja) (288, 104, 319) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (289, 104, 320) Mapa.hoja) (296, 116, 326) Mapa.hoja))))))
      (290, 115, 321)
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (315, 114, 328) Mapa.hoja) (299, 110, 329) (Mapa.nodo 0 Mapa.hoja (291, 109, 322) Mapa.hoja)) (301, 106, 331) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (292, 105, 323) Mapa.hoja) (286, 105, 318) Mapa.hoja)) (304, 106, 334) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (293, 105, 324) Mapa.hoja) (304, 106, 336) Mapa.hoja) (294, 105, 325) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (306, 106, 339) Mapa.hoja) (316, 112, 343) Mapa.hoja)))
            (319, 107, 344)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (304, 106, 337) Mapa.hoja) (306, 106, 340) Mapa.hoja) (324, 108, 349) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (295, 117, 327) Mapa.hoja) (332, 117, 353) Mapa.hoja)) (308, 113, 342) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (298, 111, 330) Mapa.hoja) (300, 107, 332) Mapa.hoja) (329, 109, 358) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (302, 106, 333) Mapa.hoja) (303, 107, 335) Mapa.hoja))))
          (310, 107, 346)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (311, 107, 347) Mapa.hoja) (311, 107, 348) (Mapa.nodo 0 Mapa.hoja (307, 107, 341) Mapa.hoja)) (331, 110, 363) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (313, 118, 351) Mapa.hoja) (315, 114, 354) Mapa.hoja)) (316, 112, 355) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (317, 108, 357) Mapa.hoja) (319, 107, 360) Mapa.hoja) (312, 109, 350) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (333, 116, 370) Mapa.hoja) (327, 115, 365) Mapa.hoja)))
            (316, 112, 356)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (336, 112, 373) Mapa.hoja) (354, 111, 374) Mapa.hoja) (338, 109, 375) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (330, 108, 368) Mapa.hoja) (338, 109, 376) Mapa.hoja)) (321, 108, 361) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (342, 109, 380) Mapa.hoja) (323, 108, 362) Mapa.hoja) (344, 111, 383) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (331, 110, 369) Mapa.hoja) (325, 111, 364) Mapa.hoja)))))
        (329, 109, 367)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (338, 109, 377) Mapa.hoja) (358, 110, 390) (Mapa.nodo 0 Mapa.hoja (341, 110, 381) Mapa.hoja)) (360, 110, 392) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (332, 117, 371) Mapa.hoja) (369, 117, 396) Mapa.hoja)) (334, 113, 372) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (346, 110, 386) Mapa.hoja) (346, 110, 387) Mapa.hoja) (347, 110, 388) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (339, 110, 378) Mapa.hoja) (340, 109, 379) Mapa.hoja)))
            (349, 111, 391)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (342, 109, 382) Mapa.hoja) (350, 111, 393) Mapa.hoja) (345, 112, 385) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (351, 118, 394) Mapa.hoja) (353, 114, 397) Mapa.hoja)) (354, 111, 398) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (358, 110, 401) Mapa.hoja) (361, 112, 404) Mapa.hoja) (362, 113, 406) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (370, 116, 413) Mapa.hoja) (364, 115, 408) Mapa.hoja))))
          (372, 113, 415)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (365, 112, 409) Mapa.hoja) (355, 111, 399) Mapa.hoja) (375, 112, 418) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (356, 111, 400) Mapa.hoja) (377, 112, 421) Mapa.hoja)) (366, 111, 410) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (359, 112, 403) Mapa.hoja) (380, 113, 424) Mapa.hoja) (361, 112, 405) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (367, 113, 411) Mapa.hoja) (381, 114, 426) Mapa.hoja)))
            (363, 119, 407)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (391, 115, 430) Mapa.hoja) (374, 113, 419) Mapa.hoja) (395, 113, 433) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (379, 114, 425) Mapa.hoja) (381, 114, 427) Mapa.hoja)) (368, 114, 412) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (383, 120, 429) Mapa.hoja) (371, 114, 416) Mapa.hoja) (402, 116, 442) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (373, 112, 417) Mapa.hoja) (385, 114, 432) Mapa.hoja))))))))
  (375, 112, 420)
  (Mapa.nodo 197
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (376, 113, 422) Mapa.hoja) (378, 113, 423) (Mapa.nodo 0 Mapa.hoja (405, 115, 448) Mapa.hoja)) (388, 115, 436) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (389, 115, 437) Mapa.hoja) (389, 115, 438) Mapa.hoja)) (391, 115, 440) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (393, 113, 444) Mapa.hoja) (396, 114, 446) Mapa.hoja) (397, 114, 447) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (407, 120, 455) Mapa.hoja) (433, 119, 457) Mapa.hoja)))
            (409, 116, 458)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (391, 115, 441) Mapa.hoja) (411, 115, 460) Mapa.hoja) (403, 114, 452) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (394, 115, 445) Mapa.hoja) (414, 116, 463) Mapa.hoja)) (404, 115, 453) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (414, 116, 465) Mapa.hoja) (398, 116, 449) Mapa.hoja) (416, 117, 468) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (399, 116, 450) Mapa.hoja) (420, 117, 471) Mapa.hoja))))
          (401, 116, 451)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (430, 119, 475) Mapa.hoja) (421, 120, 474) (Mapa.nodo 0 Mapa.hoja (406, 121, 456) Mapa.hoja)) (408, 117, 459) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (437, 117, 481) Mapa.hoja) (414, 116, 466) Mapa.hoja)) (405, 115, 454) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (417, 118, 469) Mapa.hoja) (419, 118, 472) Mapa.hoja) (444, 118, 488) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (446, 122, 490) Mapa.hoja) (423, 122, 477) Mapa.hoja)))
            (424, 118, 479)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (449, 119, 493) Mapa.hoja) (410, 116, 461) Mapa.hoja) (450, 118, 496) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (412, 116, 462) Mapa.hoja) (413, 117, 464) Mapa.hoja)) (426, 117, 483) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (427, 116, 484) Mapa.hoja) (427, 116, 485) Mapa.hoja) (418, 117, 470) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (429, 119, 487) Mapa.hoja) (420, 117, 473) Mapa.hoja)))))
        (430, 119, 489)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (422, 121, 476) Mapa.hoja) (453, 124, 506) (Mapa.nodo 0 Mapa.hoja (423, 122, 478) Mapa.hoja)) (424, 118, 480) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (435, 117, 495) Mapa.hoja) (437, 117, 498) Mapa.hoja)) (442, 118, 501) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (431, 123, 491) Mapa.hoja) (455, 124, 513) Mapa.hoja) (448, 123, 508) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (432, 123, 492) Mapa.hoja) (458, 120, 516) Mapa.hoja)))
            (449, 119, 509)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (460, 119, 519) Mapa.hoja) (450, 118, 510) Mapa.hoja) (462, 119, 521) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (451, 118, 511) Mapa.hoja) (462, 119, 522) Mapa.hoja)) (439, 118, 499) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (466, 118, 526) Mapa.hoja) (441, 117, 500) Mapa.hoja) (468, 119, 529) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (442, 118, 502) Mapa.hoja) (443, 120, 504) Mapa.hoja))))
          (471, 121, 532)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (445, 120, 505) Mapa.hoja) (499, 124, 536) Mapa.hoja) (453, 124, 512) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (447, 125, 507) Mapa.hoja) (487, 122, 539) Mapa.hoja)) (458, 120, 518) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (460, 119, 520) Mapa.hoja) (462, 119, 523) Mapa.hoja) (492, 120, 544) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (465, 119, 527) Mapa.hoja) (494, 119, 547) Mapa.hoja)))
            (470, 122, 533)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (498, 122, 550) Mapa.hoja) (454, 125, 514) Mapa.hoja) (501, 127, 553) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (475, 123, 538) Mapa.hoja) (457, 121, 517) Mapa.hoja)) (476, 121, 540) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (477, 120, 541) Mapa.hoja) (478, 120, 542) Mapa.hoja) (463, 120, 524) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (464, 119, 525) Mapa.hoja) (480, 120, 545) Mapa.hoja))))))
      (466, 118, 528)
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (504, 121, 562) Mapa.hoja) (469, 121, 531) (Mapa.nodo 0 Mapa.hoja (505, 123, 565) Mapa.hoja)) (471, 121, 534) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (483, 123, 551) Mapa.hoja) (474, 126, 537) Mapa.hoja)) (484, 126, 552) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (486, 124, 555) Mapa.hoja) (480, 120, 546) Mapa.hoja) (481, 120, 548) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (496, 122, 564) Mapa.hoja) (499, 124, 567) Mapa.hoja)))
            (500, 127, 569)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (509, 126, 577) Mapa.hoja) (502, 125, 571) Mapa.hoja) (486, 124, 556) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (510, 125, 579) Mapa.hoja) (488, 122, 557) Mapa.hoja)) (514, 122, 582) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (489, 121, 558) Mapa.hoja) (516, 122, 585) Mapa.hoja) (490, 121, 559) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (518, 122, 588) Mapa.hoja) (503, 121, 572) Mapa.hoja))))
          (493, 121, 561)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (521, 122, 591) Mapa.hoja) (504, 121, 573) (Mapa.nodo 0 Mapa.hoja (495, 122, 563) Mapa.hoja)) (505, 123, 574) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (497, 124, 566) Mapa.hoja) (526, 125, 596) Mapa.hoja)) (499, 124, 568) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (506, 125, 575) Mapa.hoja) (527, 126, 598) Mapa.hoja) (501, 127, 570) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (509, 126, 578) Mapa.hoja) (511, 126, 580) Mapa.hoja)))
            (513, 123, 583)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (515, 123, 586) Mapa.hoja) (545, 123, 607) Mapa.hoja) (548, 123, 609) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (525, 126, 597) Mapa.hoja) (527, 126, 599) Mapa.hoja)) (507, 128, 576) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (529, 128, 601) Mapa.hoja) (530, 127, 602) Mapa.hoja) (556, 125, 617) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (512, 123, 581) Mapa.hoja) (514, 122, 584) Mapa.hoja)))))
        (533, 124, 606)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (516, 122, 587) Mapa.hoja) (517, 123, 589) (Mapa.nodo 0 Mapa.hoja (557, 125, 623) Mapa.hoja)) (519, 122, 590) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (520, 123, 592) Mapa.hoja) (522, 123, 594) Mapa.hoja)) (524, 125, 595) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (561, 127, 630) Mapa.hoja) (537, 127, 612) Mapa.hoja) (528, 127, 600) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (538, 129, 614) Mapa.hoja) (542, 124, 619) Mapa.hoja)))
            (546, 124, 622)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (548, 123, 625) Mapa.hoja) (549, 124, 627) Mapa.hoja) (550, 124, 628) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (551, 126, 629) Mapa.hoja) (539, 129, 615) Mapa.hoja)) (564, 129, 640) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (540, 128, 616) Mapa.hoja) (566, 127, 643) Mapa.hoja) (541, 126, 618) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (542, 124, 620) Mapa.hoja) (569, 126, 646) Mapa.hoja))))
          (544, 125, 621)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (571, 126, 649) Mapa.hoja) (557, 125, 634) Mapa.hoja) (573, 125, 651) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (558, 124, 635) Mapa.hoja) (548, 123, 626) Mapa.hoja)) (559, 125, 636) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (575, 126, 654) Mapa.hoja) (560, 125, 637) Mapa.hoja) (577, 126, 656) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (552, 128, 631) Mapa.hoja) (579, 129, 659) Mapa.hoja)))
            (553, 128, 632)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (583, 131, 662) Mapa.hoja) (555, 130, 633) Mapa.hoja) (563, 130, 641) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (565, 128, 644) Mapa.hoja) (568, 127, 647) Mapa.hoja)) (598, 127, 669) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (577, 126, 657) Mapa.hoja) (561, 127, 638) Mapa.hoja) (580, 130, 660) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (614, 131, 675) Mapa.hoja) (562, 130, 639) Mapa.hoja)))))))
    (584, 131, 665)
    (Mapa.nodo 98
      (Mapa.nodo 49
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (564, 129, 642) Mapa.hoja) (620, 129, 679) (Mapa.nodo 0 Mapa.hoja (567, 125, 645) Mapa.hoja)) (609, 127, 681) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (569, 126, 648) Mapa.hoja) (570, 127, 650) Mapa.hoja)) (572, 126, 652) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (574, 124, 653) Mapa.hoja) (630, 128, 688) Mapa.hoja) (588, 127, 671) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (578, 127, 658) Mapa.hoja) (589, 128, 673) Mapa.hoja)))
            (581, 129, 661)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (592, 131, 676) Mapa.hoja) (585, 129, 667) Mapa.hoja) (596, 126, 680) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (599, 128, 683) Mapa.hoja) (600, 127, 685) Mapa.hoja)) (601, 125, 686) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (603, 128, 689) Mapa.hoja) (606, 130, 692) Mapa.hoja) (616, 133, 700) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (607, 132, 694) Mapa.hoja) (593, 132, 677) Mapa.hoja))))
          (619, 131, 703)
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (608, 130, 695) Mapa.hoja) (621, 128, 705) (Mapa.nodo 0 Mapa.hoja (609, 127, 696) Mapa.hoja)) (597, 128, 682) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (624, 129, 708) Mapa.hoja) (599, 128, 684) Mapa.hoja)) (610, 129, 697) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (625, 130, 710) Mapa.hoja) (611, 128, 698) Mapa.hoja) (627, 129, 713) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (612, 126, 699) Mapa.hoja) (629, 127, 716) Mapa.hoja)))
            (603, 128, 690)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (633, 130, 719) Mapa.hoja) (605, 129, 691) Mapa.hoja) (635, 131, 722) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (606, 130, 693) Mapa.hoja) (646, 133, 725) Mapa.hoja)) (623, 130, 709) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (625, 130, 711) Mapa.hoja) (627, 129, 714) Mapa.hoja) (629, 127, 717) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (632, 131, 720) Mapa.hoja) (656, 131, 733) Mapa.hoja)))))
        (615, 134, 701)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (657, 136, 735) Mapa.hoja) (617, 133, 702) (Mapa.nodo 0 Mapa.hoja (618, 132, 704) Mapa.hoja)) (620, 129, 706) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (622, 129, 707) Mapa.hoja) (661, 131, 742) Mapa.hoja)) (638, 131, 727) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (639, 130, 728) Mapa.hoja) (639, 130, 729) Mapa.hoja) (640, 128, 730) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (662, 129, 746) Mapa.hoja) (631, 129, 718) Mapa.hoja)))
            (633, 130, 721)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (643, 135, 734) Mapa.hoja) (645, 134, 737) Mapa.hoja) (646, 133, 738) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (647, 130, 740) Mapa.hoja) (648, 130, 741) Mapa.hoja)) (640, 128, 731) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (655, 130, 748) Mapa.hoja) (665, 136, 754) Mapa.hoja) (658, 135, 749) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (646, 133, 739) Mapa.hoja) (659, 134, 750) Mapa.hoja))))
          (685, 134, 758)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (660, 131, 751) Mapa.hoja) (669, 132, 759) Mapa.hoja) (649, 132, 743) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (671, 133, 762) Mapa.hoja) (650, 132, 744) Mapa.hoja)) (675, 132, 765) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (652, 131, 745) Mapa.hoja) (654, 130, 747) Mapa.hoja) (676, 131, 767) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (669, 132, 760) Mapa.hoja) (661, 131, 752) Mapa.hoja)))
            (672, 134, 763)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (674, 133, 766) Mapa.hoja) (664, 137, 755) Mapa.hoja) (693, 138, 775) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (666, 134, 756) Mapa.hoja) (678, 133, 768) Mapa.hoja)) (679, 132, 769) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (679, 132, 770) Mapa.hoja) (673, 133, 764) Mapa.hoja) (682, 138, 773) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (684, 135, 776) Mapa.hoja) (685, 134, 777) Mapa.hoja))))))
      (681, 134, 772)
      (Mapa.nodo 48
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (694, 137, 785) Mapa.hoja) (690, 136, 783) (Mapa.nodo 0 Mapa.hoja (696, 136, 787) Mapa.hoja)) (691, 135, 784) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (685, 134, 778) Mapa.hoja) (699, 134, 790) Mapa.hoja)) (687, 133, 779) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (701, 135, 793) Mapa.hoja) (688, 134, 781) Mapa.hoja) (689, 139, 782) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (694, 137, 786) Mapa.hoja) (710, 136, 798) Mapa.hoja)))
            (698, 135, 791)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (711, 135, 800) Mapa.hoja) (702, 140, 795) Mapa.hoja) (695, 137, 788) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (704, 137, 797) Mapa.hoja) (697, 135, 789) Mapa.hoja)) (699, 134, 792) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (708, 138, 802) Mapa.hoja) (705, 136, 799) Mapa.hoja) (715, 142, 808) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (707, 141, 801) Mapa.hoja) (717, 139, 811) Mapa.hoja))))
          (708, 138, 803)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (709, 138, 805) Mapa.hoja) (713, 137, 807) Mapa.hoja) (719, 138, 814) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (714, 143, 809) Mapa.hoja) (716, 140, 812) Mapa.hoja)) (721, 144, 816) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (722, 141, 818) Mapa.hoja) (730, 142, 821) Mapa.hoja) (718, 139, 813) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (732, 141, 824) Mapa.hoja) (720, 139, 815) Mapa.hoja)))
            (721, 144, 817)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (722, 141, 819) Mapa.hoja) (726, 140, 823) Mapa.hoja) (728, 140, 826) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (734, 146, 830) Mapa.hoja) (729, 145, 827) Mapa.hoja)) (723, 145, 820) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (737, 143, 833) Mapa.hoja) (730, 142, 828) Mapa.hoja) (739, 142, 836) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (731, 141, 829) Mapa.hoja) (727, 142, 825) Mapa.hoja)))))
        (747, 145, 840)
        (Mapa.nodo 24
          (Mapa.nodo 12
            (Mapa.nodo 6 (Mapa.nodo 3 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (737, 143, 835) Mapa.hoja) (739, 142, 838) (Mapa.nodo 0 Mapa.hoja (733, 147, 831) Mapa.hoja)) (750, 149, 844) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (735, 146, 832) Mapa.hoja) (736, 144, 834) Mapa.hoja)) (742, 144, 841) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (743, 143, 842) Mapa.hoja) (744, 148, 843) Mapa.hoja) (746, 147, 846) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (753, 149, 852) Mapa.hoja) (751, 148, 851) Mapa.hoja)))
            (746, 147, 847)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (754, 148, 854) Mapa.hoja) (748, 145, 848) Mapa.hoja) (758, 145, 857) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (749, 144, 849) Mapa.hoja) (750, 149, 850) Mapa.hoja)) (753, 149, 853) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (755, 149, 855) Mapa.hoja) (757, 146, 858) Mapa.hoja) (768, 146, 864) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (759, 150, 860) Mapa.hoja) (760, 150, 861) Mapa.hoja))))
          (770, 148, 868)
          (Mapa.nodo 11
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (756, 146, 856) Mapa.hoja) (758, 145, 859) Mapa.hoja) (763, 147, 865) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (767, 147, 870) Mapa.hoja) (764, 151, 866) Mapa.hoja)) (773, 152, 874) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (765, 151, 867) Mapa.hoja) (775, 150, 877) Mapa.hoja) (766, 149, 869) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (767, 147, 871) Mapa.hoja) (778, 149, 880) Mapa.hoja)))
            (769, 148, 872)
            (Mapa.nodo 5 (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (772, 153, 875) Mapa.hoja) (774, 151, 878) Mapa.hoja) (787, 150, 885) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (771, 152, 873) Mapa.hoja) (773, 152, 876) Mapa.hoja)) (788, 152, 887) (Mapa.nodo 2 (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (776, 148, 879) Mapa.hoja) (780, 152, 884) Mapa.hoja) (785, 149, 888) (Mapa.nodo 1 (Mapa.nodo 0 Mapa.hoja (789, 151, 890) Mapa.hoja) (787, 150, 889) Mapa.hoja)))))))))

/-- Primer ciclo de frontera: vertices orientados y aristas. -/
def ciclo1V : List Nat := [
  0,
  1,
  5,
  3,
  6,
  9,
  16,
  12,
  17,
  20,
  27,
  23,
  28,
  31,
  38,
  34,
  39,
  42,
  49,
  45,
  50,
  53,
  60,
  56,
  61,
  64,
  71,
  67,
  72,
  75,
  82,
  78,
  83,
  86,
  93,
  89,
  94,
  97,
  104,
  100,
  105,
  108,
  115,
  111,
  116,
  119,
  126,
  122,
  127,
  130,
  137,
  133,
  138,
  141,
  148,
  144,
  149,
  152,
  159,
  155,
  160,
  163,
  170,
  166,
  171,
  174,
  181,
  177,
  182,
  185,
  192,
  188,
  193,
  196,
  203,
  199,
  204,
  207,
  214,
  210,
  215,
  218,
  225,
  221,
  226,
  229,
  236,
  232,
  237,
  240,
  247,
  243,
  248,
  251,
  258,
  254,
  259,
  262,
  269,
  265,
  271,
  270,
  278,
  289,
  294,
  306,
  307,
  324,
  312,
  331,
  325,
  345,
  362,
  368,
  389,
  401,
  420,
  444,
  430,
  421,
  422,
  446,
  431,
  453,
  447,
  474,
  500,
  507,
  538,
  555,
  583,
  582,
  591,
  614,
  606,
  635,
  634,
  642,
  656,
  633,
  632,
  641,
  663,
  677,
  676,
  654,
  662,
  640,
  653,
  628,
  627,
  639,
  652,
  675,
  674,
  681,
  692,
  688,
  701,
  700,
  706,
  711,
  699,
  698,
  705,
  713,
  719,
  720,
  728,
  732,
  727,
  740,
  739,
  743,
  749,
  758,
  768,
  763,
  769,
  778,
  777,
  781,
  787,
  789,
  788,
  784,
  786,
  780,
  783,
  773,
  772,
  779,
  782,
  771,
  764,
  759,
  750,
  744,
  733,
  734,
  729,
  721,
  714,
  715,
  707,
  702,
  689,
  682,
  664,
  644,
  657,
  643,
  615,
  616,
  607,
  592,
  562,
  539,
  529,
  501,
  484,
  454,
  455,
  448,
  423,
  406,
  407,
  390,
  383,
  363,
  351,
  332,
  314,
  326,
  313,
  295,
  296,
  290,
  279,
  272,
  273,
  284,
  280,
  291,
  285,
  300,
  301,
  292,
  281,
  274,
  275,
  268,
  264,
  261,
  267,
  263,
  266,
  260,
  257,
  253,
  250,
  256,
  252,
  255,
  249,
  246,
  242,
  239,
  245,
  241,
  244,
  238,
  235,
  231,
  228,
  234,
  230,
  233,
  227,
  224,
  220,
  217,
  223,
  219,
  222,
  216,
  213,
  209,
  206,
  212,
  208,
  211,
  205,
  202,
  198,
  195,
  201,
  197,
  200,
  194,
  191,
  187,
  184,
  190,
  186,
  189,
  183,
  180,
  176,
  173,
  179,
  175,
  178,
  172,
  169,
  165,
  162,
  168,
  164,
  167,
  161,
  158,
  154,
  151,
  157,
  153,
  156,
  150,
  147,
  143,
  140,
  146,
  142,
  145,
  139,
  136,
  132,
  129,
  135,
  131,
  134,
  128,
  125,
  121,
  118,
  124,
  120,
  123,
  117,
  114,
  110,
  107,
  113,
  109,
  112,
  106,
  103,
  99,
  96,
  102,
  98,
  101,
  95,
  92,
  88,
  85,
  91,
  87,
  90,
  84,
  81,
  77,
  74,
  80,
  76,
  79,
  73,
  70,
  66,
  63,
  69,
  65,
  68,
  62,
  59,
  55,
  52,
  58,
  54,
  57,
  51,
  48,
  44,
  41,
  47,
  43,
  46,
  40,
  37,
  33,
  30,
  36,
  32,
  35,
  29,
  26,
  22,
  19,
  25,
  21,
  24,
  18,
  15,
  11,
  8,
  14,
  10,
  13,
  7,
  4,
  2]
def ciclo1 : List Nat := [
  0,
  2,
  4,
  5,
  7,
  12,
  16,
  17,
  19,
  24,
  28,
  29,
  31,
  36,
  40,
  41,
  43,
  48,
  52,
  53,
  55,
  60,
  64,
  65,
  67,
  72,
  76,
  77,
  79,
  84,
  88,
  89,
  91,
  96,
  100,
  101,
  103,
  108,
  112,
  113,
  115,
  120,
  124,
  125,
  127,
  132,
  136,
  137,
  139,
  144,
  148,
  149,
  151,
  156,
  160,
  161,
  163,
  168,
  172,
  173,
  175,
  180,
  184,
  185,
  187,
  192,
  196,
  197,
  199,
  204,
  208,
  209,
  211,
  216,
  220,
  221,
  223,
  228,
  232,
  233,
  235,
  240,
  244,
  245,
  247,
  252,
  256,
  257,
  259,
  264,
  268,
  269,
  271,
  276,
  280,
  281,
  283,
  288,
  292,
  293,
  295,
  296,
  306,
  320,
  325,
  339,
  341,
  349,
  350,
  363,
  364,
  385,
  406,
  412,
  438,
  451,
  473,
  488,
  475,
  474,
  476,
  490,
  491,
  506,
  507,
  537,
  569,
  576,
  614,
  633,
  662,
  663,
  675,
  692,
  693,
  722,
  723,
  733,
  721,
  719,
  720,
  732,
  753,
  767,
  747,
  746,
  731,
  730,
  715,
  713,
  714,
  729,
  745,
  765,
  766,
  772,
  780,
  781,
  793,
  794,
  800,
  792,
  790,
  791,
  799,
  807,
  814,
  815,
  826,
  824,
  825,
  837,
  838,
  842,
  849,
  859,
  864,
  865,
  872,
  880,
  881,
  885,
  889,
  890,
  887,
  886,
  884,
  883,
  876,
  874,
  875,
  882,
  873,
  866,
  860,
  850,
  843,
  831,
  830,
  827,
  817,
  809,
  808,
  801,
  795,
  782,
  773,
  755,
  736,
  735,
  734,
  701,
  700,
  694,
  676,
  639,
  615,
  601,
  570,
  552,
  514,
  513,
  508,
  478,
  456,
  455,
  439,
  429,
  407,
  394,
  371,
  353,
  352,
  351,
  327,
  326,
  321,
  308,
  299,
  298,
  300,
  309,
  310,
  316,
  317,
  331,
  323,
  312,
  302,
  301,
  294,
  291,
  286,
  287,
  290,
  289,
  284,
  282,
  279,
  274,
  275,
  278,
  277,
  272,
  270,
  267,
  262,
  263,
  266,
  265,
  260,
  258,
  255,
  250,
  251,
  254,
  253,
  248,
  246,
  243,
  238,
  239,
  242,
  241,
  236,
  234,
  231,
  226,
  227,
  230,
  229,
  224,
  222,
  219,
  214,
  215,
  218,
  217,
  212,
  210,
  207,
  202,
  203,
  206,
  205,
  200,
  198,
  195,
  190,
  191,
  194,
  193,
  188,
  186,
  183,
  178,
  179,
  182,
  181,
  176,
  174,
  171,
  166,
  167,
  170,
  169,
  164,
  162,
  159,
  154,
  155,
  158,
  157,
  152,
  150,
  147,
  142,
  143,
  146,
  145,
  140,
  138,
  135,
  130,
  131,
  134,
  133,
  128,
  126,
  123,
  118,
  119,
  122,
  121,
  116,
  114,
  111,
  106,
  107,
  110,
  109,
  104,
  102,
  99,
  94,
  95,
  98,
  97,
  92,
  90,
  87,
  82,
  83,
  86,
  85,
  80,
  78,
  75,
  70,
  71,
  74,
  73,
  68,
  66,
  63,
  58,
  59,
  62,
  61,
  56,
  54,
  51,
  46,
  47,
  50,
  49,
  44,
  42,
  39,
  34,
  35,
  38,
  37,
  32,
  30,
  27,
  22,
  23,
  26,
  25,
  20,
  18,
  15,
  10,
  11,
  14,
  13,
  8,
  6,
  3,
  1]

/-- Segundo ciclo de frontera (vacio si la frontera es un solo ciclo). -/
def ciclo2V : List Nat := [
  685,
  691,
  696,
  695,
  708,
  712,
  709,
  704,
  710,
  697]
def ciclo2 : List Nat := [
  777,
  784,
  787,
  788,
  802,
  804,
  797,
  798,
  789,
  778]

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
  8,
  7,
  8,
  8,
  7,
  9,
  9,
  12,
  10,
  10,
  11,
  12,
  11,
  11,
  12,
  2,
  3,
  3,
  5,
  6,
  2,
  3,
  4,
  5,
  6,
  7,
  8,
  9,
  10,
  11,
  12,
  13,
  14,
  15,
  16,
  17,
  18,
  19,
  20,
  21,
  22,
  23,
  24,
  25]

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
  55,
  54,
  58,
  16,
  76,
  57,
  59,
  67,
  62,
  62,
  65,
  69,
  66,
  65,
  67,
  19,
  72,
  1,
  22,
  75,
  18,
  77,
  78,
  79,
  80,
  81,
  82,
  83,
  84,
  85,
  86,
  87,
  88,
  89,
  90,
  91,
  92,
  93,
  94,
  95,
  96,
  97,
  98,
  99]

/-- Una union en T: el vertice `v` cae estrictamente dentro del segmento
original `a`-`b` de una ficha. -/
structure Tj where
  v : Nat
  a : Nat
  b : Nat

/-- Las uniones en T detectadas al subdividir. -/
def tjunctions : List Tj := [
  { v := 288, a := 293, b := 282 },
  { v := 306, a := 311, b := 294 },
  { v := 315, a := 308, b := 327 },
  { v := 319, a := 330, b := 309 },
  { v := 354, a := 346, b := 365 },
  { v := 358, a := 366, b := 348 },
  { v := 359, a := 366, b := 349 },
  { v := 370, a := 384, b := 364 },
  { v := 381, a := 367, b := 388 },
  { v := 393, a := 385, b := 403 },
  { v := 396, a := 404, b := 386 },
  { v := 398, a := 405, b := 387 },
  { v := 437, a := 451, b := 425 },
  { v := 443, a := 452, b := 429 },
  { v := 458, a := 449, b := 476 },
  { v := 460, a := 450, b := 477 },
  { v := 492, a := 503, b := 479 },
  { v := 497, a := 505, b := 482 },
  { v := 509, a := 502, b := 530 },
  { v := 527, a := 506, b := 537 },
  { v := 541, a := 556, b := 531 },
  { v := 546, a := 557, b := 534 },
  { v := 549, a := 535, b := 559 },
  { v := 552, a := 561, b := 536 },
  { v := 577, a := 588, b := 560 },
  { v := 592, a := 584, b := 607 },
  { v := 597, a := 609, b := 586 },
  { v := 625, a := 610, b := 638 },
  { v := 627, a := 639, b := 611 },
  { v := 629, a := 640, b := 612 },
  { v := 645, a := 636, b := 658 },
  { v := 649, a := 661, b := 637 },
  { v := 669, a := 678, b := 660 },
  { v := 694, a := 703, b := 690 },
  { v := 710, a := 704, b := 713 },
  { v := 737, a := 730, b := 742 },
  { v := 753, a := 751, b := 760 },
  { v := 766, a := 770, b := 761 }]

def V : Nat := coords.length
def E : Nat := 891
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

theorem V_eq : V = 790 := by decide
theorem E_eq : E = 891 := by decide
theorem F_eq : F = 101 := by decide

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
theorem euler : V + F = E := by decide

/-- Toda arista interior es compartida: ninguna arista queda sin cara. -/
theorem incidencias_positivas :
    (iota E 0).all (fun e => decide (1 ≤ incidencia e)) = true := by decide

/-- Toda arista tiene incidencia 1 (frontera) o 2 (interior). -/
theorem incidencia_acotada :
    (iota E 0).all (fun e => decide (incidencia e ≤ 2)) = true := by decide

/-- Suma de incidencias: `2 * 460 + 431 = 77 * 13 + 38`. -/
theorem incidencias_suma :
    (iota E 0).foldl (fun acc e => acc + incidencia e) 0 = 1351 := by decide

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

/-- La marca tiene exactamente `431` aristas. -/
theorem marca_suma : marcaMapa.suma = 431 := by decide

/-- La frontera se parte en ciclos simples con vertices disjuntos. -/
theorem ciclo1_simple : esCicloSimple ciclo1V ciclo1 = true := by decide
theorem ciclo1_len : ciclo1.length = 421 := by decide
/-- El segundo ciclo de frontera es simple y no toca al primero. -/
theorem ciclo2_simple : esCicloSimple ciclo2V ciclo2 = true := by decide
theorem ciclos_disjuntos : disjuntos ciclo1V ciclo2V = true := by decide
theorem ciclo2_len : ciclo2.length = 10 := by decide

/-- Cada cara subdividida tiene al menos las 13 aristas de la ficha. -/
theorem caras_tamano :
    caras.all (fun c => decide (13 ≤ c.length)) = true := by decide

/-- El total de aristas de cara es `101 * 13` mas una por union en T. -/
theorem cadenas_conteo :
    (caras.foldl (fun acc c => acc + c.length) 0) = 101 * 13 + 38 := by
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
theorem tj_conteo : tjunctions.length = 38 := by decide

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

#print axioms CoronaH16.V_eq
#print axioms CoronaH16.coords_nodup
#print axioms CoronaH16.incidencias_histograma
#print axioms CoronaH16.incidencia_acotada
#print axioms CoronaH16.euler
#print axioms CoronaH16.frontera_exacta
#print axioms CoronaH16.marca_desde_ciclos
#print axioms CoronaH16.ciclo1_simple
#print axioms CoronaH16.caras_tamano
#print axioms CoronaH16.cadenas_conteo
#print axioms CoronaH16.padre_hechos
#print axioms CoronaH16.conexo
#print axioms CoronaH16.dual_conexo
#print axioms CoronaH16.tj_sonoras

end CoronaH16
