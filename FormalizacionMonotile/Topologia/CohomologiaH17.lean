import FormalizacionMonotile.Topologia.Base

/-! # CohomologiaH17: pairing, Stokes discreto y obstruccion al relleno

H16 certifica los numeros de Betti. Este modulo da el paso dual: un cociclo
`alpha` que *detecta* el generador `z_gen` de `H1(K;Z)` y un teorema de
obstruccion que impide rellenar ese ciclo con una 2-cadena.

Una 1-cadena es una lista de pares `(arista, coeficiente)` con solo las
entradas no nulas. El pairing con un cociclo `alpha` es

    punto alpha z = sum_(i, x) in alpha  x * coef z i,

donde `coef z i` suma *todas* las apariciones de la arista `i`. Al sumar todas
las apariciones, `punto` se distribuye sobre la concatenacion de cadenas sin
exigir orden ni fusion de indices: una 2-cadena se guarda como la lista de sus
caras orientadas, con repeticiones incluidas.

Que se demuestra:
* `punto_append` y `punto_escala`: bilinealidad del pairing.
* `stokes`: `punto alpha (comb filas w) = puntoF (delta alpha filas) w`, la
  version discreta de `int_M d beta = int_dM beta`.
* `obstruccion`: si `delta alpha filas = 0` y `punto alpha z != 0`, no existe
  `w` con `comb filas w = z`. Es el criterio de Stokes: un ciclo con periodo
  no nulo no puede ser borde.
* El certificado concreto del anillo H14: `delta alpha filas = 0`,
  `punto alpha z_gen = 1`, `punto alpha z_ext = -1`, `punto alpha z_int = 1`
  por `decide` sobre las tablas literales, y de ahi `no_relleno`.

Alcance honesto: `stokes` y `obstruccion` son algebra exacta sobre listas; no
construyen el complejo como cociente de tipos. Que las tablas correspondan al
layout lo certifican el generador y el verificador de Python. El certificado
Lean es un testigo concreto del anillo; los discos (H15 y H14 menos la ficha
57) se certifican como rellenables en Python, no aqui. Sin `sorry`, `admit`,
`axiom` propio ni `native_decide`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace CohomologiaH17

set_option maxRecDepth 10000

/-- Menos uno, como constante para no repetir el literal negativo. -/
def m1 : Int := -1

/-- Coeficiente total de la arista `e` en la cadena `z`. -/
def coef : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (i, x) :: rest, e => (if i = e then x else 0) + coef rest e

/-- Pairing cociclo/cadena en aristas. -/
def punto : List (Nat × Int) → List (Nat × Int) → Int
  | [], _ => 0
  | (i, x) :: as, z => x * coef z i + punto as z

/-- Multiplicacion de una cadena por un entero, entrada a entrada. -/
def escala (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (i, x) :: xs => (i, x * c) :: escala c xs

/-- Concatenacion de una lista de cadenas: suma formal con repeticiones. -/
def concat : List (List (Nat × Int)) → List (Nat × Int)
  | [] => []
  | z :: zs => z ++ concat zs

/-- Borde de la 2-cadena con coeficientes `w` sobre las filas dadas. -/
def comb (filas : List (List (Nat × Int))) (w : List Int) : List (Nat × Int) :=
  concat ((filas.zip w).map (fun p => escala p.2 p.1))

/-- Coborde de un cociclo: un coeficiente por cara. -/
def delta (alpha : List (Nat × Int)) (filas : List (List (Nat × Int))) : List Int :=
  filas.map (punto alpha)

/-- Pairing denso cara/cara (coeficientes de una 2-cadena por cara). -/
def puntoF : List Int → List Int → Int
  | a :: as, z :: zs => a * z + puntoF as zs
  | _, _ => 0

@[simp] theorem coef_nil (e : Nat) : coef [] e = 0 := rfl

@[simp] theorem coef_append : ∀ (z z' : List (Nat × Int)) (e : Nat),
    coef (z ++ z') e = coef z e + coef z' e := by
  intro z
  induction z with
  | nil => intro z' e; simp [coef]
  | cons p z ih =>
    obtain ⟨i, x⟩ := p
    intro z' e
    simp only [List.cons_append, coef, ih]
    omega

@[simp] theorem punto_nil_l (z : List (Nat × Int)) : punto [] z = 0 := rfl

@[simp] theorem punto_nil_r : ∀ (a : List (Nat × Int)), punto a [] = 0
  | [] => rfl
  | (i, x) :: as => by simp [punto, coef, punto_nil_r as]

/-- El pairing se distribuye sobre la concatenacion de cadenas. -/
theorem punto_append : ∀ (a z z' : List (Nat × Int)),
    punto a (z ++ z') = punto a z + punto a z' := by
  intro a
  induction a with
  | nil => intro z z'; simp
  | cons p as ih =>
    obtain ⟨i, x⟩ := p
    intro z z'
    simp only [punto, coef_append, ih]
    rw [Int.mul_add]
    omega

/-- `coef` conmuta con `escala`. -/
theorem coef_escala : ∀ (c : Int) (z : List (Nat × Int)) (e : Nat),
    coef (escala c z) e = coef z e * c := by
  intro c z
  induction z with
  | nil => intro e; simp [escala, coef]
  | cons p z ih =>
    obtain ⟨i, x⟩ := p
    intro e
    simp only [escala, coef, ih]
    by_cases h : i = e
    · simp [h, Int.add_mul]
    · simp [h]

/-- El pairing es homogeneo: `punto a (c * z) = c * punto a z`. -/
theorem punto_escala : ∀ (c : Int) (a z : List (Nat × Int)),
    punto a (escala c z) = punto a z * c := by
  intro c a
  induction a with
  | nil => intro z; simp
  | cons p as ih =>
    obtain ⟨i, x⟩ := p
    intro z
    simp only [punto, coef_escala, ih, Int.add_mul, Int.mul_assoc]

@[simp] theorem comb_cons (fila : List (Nat × Int))
    (filas : List (List (Nat × Int))) (c : Int) (ws : List Int) :
    comb (fila :: filas) (c :: ws) = escala c fila ++ comb filas ws := rfl

@[simp] theorem comb_nil_r (filas : List (List (Nat × Int))) :
    comb filas [] = [] := by cases filas <;> rfl

/-- **Stokes discreto.** -/
theorem stokes : ∀ (filas : List (List (Nat × Int))) (alpha : List (Nat × Int))
    (w : List Int), punto alpha (comb filas w) = puntoF (delta alpha filas) w := by
  intro filas
  induction filas with
  | nil => intro alpha w; cases w <;> simp [comb, concat, delta, puntoF]
  | cons fila filas ih =>
    intro alpha w
    cases w with
    | nil => simp [comb_nil_r, delta, puntoF]
    | cons c ws =>
      simp only [comb_cons, delta, List.map, puntoF]
      rw [punto_append, punto_escala, ih]
      rfl

/-- Un coborde nulo empareja a cero con cualquier 2-cadena. -/
theorem puntoF_ceros : ∀ (filas : List (List (Nat × Int))) (w : List Int),
    puntoF (filas.map (fun _ => (0 : Int))) w = 0 := by
  intro filas
  induction filas with
  | nil => intro w; cases w <;> rfl
  | cons fila filas ih =>
    intro w
    cases w with
    | nil => rfl
    | cons c ws => simp [puntoF, ih]

/-- **Obstruccion al relleno.** Un ciclo `z` con `punto alpha z != 0` no es
borde, porque Stokes daria `punto alpha z = 0`. -/
theorem obstruccion (filas : List (List (Nat × Int)))
    (alpha z : List (Nat × Int))
    (hcero : delta alpha filas = filas.map (fun _ => (0 : Int)))
    (hpar : punto alpha z ≠ 0) : ¬ ∃ w, comb filas w = z := by
  rintro ⟨w, hw⟩
  have h := stokes filas alpha w
  rw [hw, hcero, puntoF_ceros] at h
  exact hpar h

/-! ## Certificado del anillo H14

Tablas emitidas desde `LAYOUT_H14_77_Z12.json` (sha256 `58c3accd55dc94f6ccd74662cef89b97d5710d2617cb232115bd82c9fdd6ed4d`): `alpha` es el
cociclo del rayo, `filas` son las filas de `d2` con las caras orientadas en
sentido horario, `zext`/`zint` las dos componentes de frontera y `zgen` el
generador. -/

def alpha : List (Nat × Int) := [(509, m1), (517, 1), (525, m1), (535, 1), (548, 1), (569, 1), (597, m1)]

def zext : List (Nat × Int) := [(0, 1), (1, m1), (2, 1), (3, m1), (4, m1), (5, 1), (6, m1), (7, m1), (8, 1), (10, 1), (11, m1), (12, 1), (13, 1), (14, m1), (18, 1), (20, m1), (21, m1), (22, 1), (24, m1), (28, m1), (29, 1), (32, 1), (33, m1), (35, m1), (37, 1), (38, 1), (39, m1), (43, 1), (51, 1), (53, 1), (61, m1), (62, 1), (63, m1), (64, 1), (65, m1), (75, m1), (76, 1), (83, m1), (97, 1), (106, m1), (118, 1), (119, m1), (124, 1), (141, m1), (150, 1), (151, m1), (163, 1), (167, 1), (168, m1), (185, 1), (186, 1), (187, m1), (188, 1), (190, m1), (200, m1), (202, m1), (203, 1), (218, m1), (219, 1), (220, m1), (225, 1), (226, m1), (249, 1), (264, m1), (281, 1), (282, m1), (288, 1), (313, m1), (326, 1), (327, m1), (345, 1), (351, m1), (374, m1), (375, 1), (387, 1), (388, m1), (404, m1), (405, 1), (406, m1), (412, 1), (413, m1), (425, m1), (426, 1), (427, m1), (431, m1), (432, 1), (433, m1), (434, m1), (435, 1), (441, 1), (442, 1), (443, m1), (444, 1), (445, 1), (446, m1), (447, 1), (448, m1), (457, 1), (458, 1), (459, m1), (465, 1), (467, m1), (477, m1), (478, 1), (479, m1), (484, 1), (485, m1), (492, m1), (493, 1), (494, m1), (502, m1), (503, 1), (504, m1), (505, m1), (506, 1), (507, m1), (511, 1), (512, 1), (513, m1), (519, 1), (520, 1), (521, m1), (526, 1), (527, 1), (529, m1), (536, m1), (537, 1), (538, 1), (539, m1), (542, 1), (543, m1), (549, m1), (550, 1), (554, 1), (555, m1), (561, 1), (562, m1), (571, 1), (572, m1), (576, m1), (577, 1), (578, m1), (584, 1), (585, m1), (586, m1), (587, 1), (588, m1), (592, m1), (593, 1), (594, 1), (595, 1), (596, m1), (597, 1), (598, 1), (599, m1), (601, 1), (602, m1)]

def zint : List (Nat × Int) := [(489, 1), (490, m1), (496, 1), (499, m1), (500, 1), (501, m1), (509, m1), (510, 1), (514, 1), (516, m1)]

def zgen : List (Nat × Int) := [(489, 1), (490, m1), (496, 1), (499, m1), (500, 1), (501, m1), (509, m1), (510, 1), (514, 1), (516, m1)]

def filas : List (List (Nat × Int)) := [
   [(13, 1), (14, m1), (15, 1), (23, m1), (25, m1), (26, 1), (30, m1), (31, 1), (36, 1), (45, m1), (46, m1), (47, 1), (56, 1), (57, m1)], [(88, 1), (89, m1), (90, 1), (100, m1), (101, m1), (102, 1), (112, m1), (113, 1), (122, 1), (132, m1), (133, m1), (134, 1), (145, 1), (146, m1)], [(48, 1), (49, m1), (50, 1), (58, m1), (59, m1), (60, 1), (73, m1), (74, 1), (91, m1), (92, m1), (93, 1), (103, 1), (113, m1), (114, 1)], [(46, 1), (47, m1), (49, 1), (56, m1), (57, 1), (58, 1), (72, m1), (73, 1), (80, m1), (88, m1), (90, m1), (91, 1), (101, 1), (102, m1)], [(70, m1), (71, 1), (79, m1), (87, 1), (89, 1), (99, m1), (100, 1), (111, m1), (112, 1), (129, m1), (130, m1), (131, 1), (143, 1)], [(23, 1), (24, m1), (30, 1), (35, m1), (43, 1), (44, m1), (45, 1), (69, m1), (70, 1), (71, m1), (72, 1), (80, 1), (87, m1)], [(54, m1), (55, 1), (66, m1), (68, 1), (77, m1), (82, 1), (83, m1), (84, 1), (106, m1), (107, 1), (108, m1), (109, 1), (120, 1), (125, m1)], [(98, m1), (99, 1), (110, m1), (111, 1), (121, m1), (127, 1), (128, m1), (129, 1), (152, m1), (154, 1), (155, m1), (156, 1), (164, 1), (172, m1)],
   [(28, m1), (29, 1), (34, m1), (41, 1), (42, m1), (44, 1), (67, m1), (69, 1), (78, m1), (79, 1), (85, m1), (86, m1), (98, 1)], [(67, 1), (68, m1), (78, 1), (84, m1), (85, 1), (86, 1), (109, m1), (110, 1), (120, m1), (121, 1), (126, m1), (127, m1), (128, 1), (142, m1)], [(152, 1), (153, m1), (154, m1), (155, 1), (170, 1), (171, m1), (173, 1), (192, m1), (205, 1), (206, m1), (207, 1), (222, 1), (231, m1)], [(107, m1), (108, 1), (119, m1), (125, 1), (126, 1), (141, m1), (142, 1), (151, m1), (153, 1), (169, m1), (170, m1), (171, 1), (191, 1)], [(267, m1), (268, 1), (283, m1), (290, m1), (291, 1), (292, 1), (314, m1), (315, 1), (328, m1), (330, 1), (354, m1), (355, m1), (356, 1), (378, 1)], [(205, m1), (206, 1), (221, m1), (230, m1), (231, 1), (232, 1), (252, m1), (253, 1), (269, m1), (270, 1), (293, m1), (294, m1), (295, 1), (316, 1)], [(167, 1), (168, m1), (169, 1), (189, m1), (191, m1), (192, 1), (204, m1), (221, 1), (227, m1), (228, m1), (229, 1), (250, 1), (251, m1)], [(228, 1), (229, m1), (230, 1), (250, m1), (251, 1), (252, 1), (268, m1), (269, 1), (291, m1), (292, m1), (293, 1), (315, m1), (329, m1), (331, 1)],
   [(265, m1), (266, 1), (282, m1), (289, 1), (290, 1), (313, m1), (314, 1), (327, m1), (328, 1), (351, m1), (352, m1), (353, 1), (376, 1)], [(189, 1), (190, m1), (204, 1), (220, m1), (225, 1), (226, m1), (227, 1), (264, m1), (265, 1), (266, m1), (267, 1), (283, 1), (289, m1)], [(0, 1), (1, m1), (2, 1), (3, m1), (4, m1), (5, 1), (6, m1), (9, 1), (15, m1), (16, m1), (17, 1), (25, 1), (26, m1)], [(7, m1), (8, 1), (9, m1), (16, 1), (17, m1), (18, 1), (31, m1), (32, 1), (36, m1), (37, 1), (48, m1), (50, m1), (52, 1), (59, 1)], [(19, 1), (20, m1), (27, 1), (33, m1), (38, 1), (39, m1), (40, 1), (63, m1), (64, 1), (65, m1), (66, 1), (77, 1), (82, m1)], [(10, 1), (11, m1), (12, 1), (19, m1), (21, m1), (22, 1), (27, m1), (34, 1), (40, m1), (41, m1), (42, 1), (54, 1), (55, m1)], [(208, m1), (209, 1), (222, m1), (232, m1), (233, 1), (235, 1), (253, m1), (254, 1), (270, m1), (271, 1), (296, m1), (297, m1), (298, 1), (317, 1)], [(143, m1), (144, 1), (156, m1), (157, 1), (164, m1), (172, 1), (173, m1), (174, 1), (207, m1), (208, 1), (209, m1), (210, 1), (223, 1), (233, m1)],
   [(130, 1), (131, m1), (132, 1), (144, m1), (145, m1), (146, 1), (157, m1), (158, 1), (165, 1), (174, m1), (175, m1), (176, 1), (193, 1), (194, m1)], [(234, 1), (235, m1), (236, 1), (254, m1), (255, m1), (256, 1), (271, m1), (272, 1), (284, 1), (299, m1), (300, m1), (301, 1), (319, 1), (320, m1)], [(177, 1), (178, m1), (179, 1), (195, m1), (196, m1), (197, 1), (211, m1), (212, 1), (237, m1), (238, m1), (239, 1), (258, 1), (272, m1)], [(175, 1), (176, m1), (178, 1), (193, m1), (194, 1), (195, 1), (210, m1), (211, 1), (223, m1), (234, m1), (236, m1), (237, 1), (255, 1), (256, m1)], [(257, 1), (258, m1), (273, 1), (284, m1), (300, 1), (301, m1), (302, 1), (334, m1), (335, 1), (336, m1), (337, 1), (347, 1), (363, m1)], [(238, 1), (239, m1), (240, 1), (257, m1), (259, m1), (260, 1), (273, m1), (285, 1), (302, m1), (303, m1), (304, 1), (321, 1), (322, m1)], [(274, m1), (275, 1), (285, m1), (303, 1), (304, m1), (306, 1), (339, m1), (340, 1), (348, m1), (349, 1), (366, m1), (367, m1), (369, 1), (383, 1)], [(337, m1), (338, 1), (347, m1), (363, 1), (364, m1), (365, 1), (397, m1), (398, 1), (410, m1), (411, 1), (425, m1), (427, m1), (429, 1), (442, 1)],
   [(399, 1), (400, m1), (401, m1), (402, 1), (428, 1), (429, m1), (430, 1), (443, m1), (458, 1), (459, m1), (460, 1), (465, 1), (479, m1)], [(321, m1), (322, 1), (338, m1), (339, 1), (348, 1), (365, m1), (366, 1), (367, 1), (398, m1), (399, m1), (400, 1), (401, 1), (411, m1), (428, m1)], [(277, m1), (278, 1), (286, m1), (305, 1), (306, m1), (307, 1), (340, m1), (341, 1), (349, m1), (350, 1), (368, m1), (370, m1), (384, 1)], [(368, 1), (369, m1), (370, 1), (383, m1), (384, m1), (385, 1), (402, m1), (403, 1), (430, m1), (431, m1), (432, 1), (444, 1), (460, m1)], [(310, 1), (311, m1), (312, 1), (324, m1), (325, m1), (326, 1), (344, m1), (345, 1), (373, m1), (374, m1), (375, 1), (387, 1), (404, m1)], [(244, 1), (245, m1), (246, 1), (261, m1), (262, m1), (263, 1), (278, m1), (280, 1), (307, m1), (308, m1), (309, 1), (323, 1), (341, m1), (342, 1)], [(342, m1), (343, 1), (350, m1), (371, 1), (372, 1), (385, m1), (386, 1), (403, m1), (405, 1), (433, m1), (434, m1), (435, 1), (445, 1)], [(279, 1), (280, m1), (287, 1), (308, 1), (309, m1), (311, 1), (323, m1), (324, 1), (343, m1), (344, 1), (371, m1), (372, m1), (373, 1), (386, m1)],
   [(186, 1), (187, m1), (188, 1), (201, m1), (202, m1), (203, 1), (217, m1), (224, 1), (246, m1), (247, m1), (248, 1), (262, 1), (263, m1)], [(218, m1), (219, 1), (224, m1), (247, 1), (248, m1), (249, 1), (279, m1), (281, 1), (287, m1), (288, 1), (310, m1), (312, m1), (325, 1)], [(183, 1), (184, m1), (185, 1), (199, m1), (200, m1), (201, 1), (216, m1), (217, 1), (243, m1), (244, m1), (245, 1), (261, 1), (276, m1), (277, 1)], [(213, 1), (214, m1), (215, m1), (216, 1), (241, 1), (242, m1), (243, 1), (260, m1), (274, 1), (275, m1), (276, 1), (286, 1), (305, m1)], [(138, 1), (139, m1), (140, 1), (148, m1), (149, m1), (150, 1), (162, m1), (163, 1), (182, m1), (183, m1), (184, 1), (199, 1), (213, m1), (215, 1)], [(92, 1), (93, m1), (94, 1), (103, m1), (104, m1), (105, 1), (115, m1), (117, 1), (135, m1), (136, m1), (137, 1), (147, 1), (159, m1), (160, 1)], [(160, m1), (161, 1), (166, m1), (180, 1), (181, 1), (197, m1), (198, 1), (212, m1), (214, 1), (240, m1), (241, m1), (242, 1), (259, 1)], [(116, 1), (117, m1), (123, 1), (136, 1), (137, m1), (139, 1), (147, m1), (148, 1), (161, m1), (162, 1), (180, m1), (181, m1), (182, 1), (198, m1)],
   [(297, 1), (298, m1), (299, 1), (318, m1), (319, m1), (320, 1), (333, m1), (334, 1), (346, 1), (360, m1), (361, m1), (362, 1), (381, 1), (382, m1)], [(335, m1), (336, 1), (346, m1), (361, 1), (362, m1), (364, 1), (395, m1), (397, 1), (409, m1), (410, 1), (422, m1), (424, m1), (426, 1), (440, 1)], [(422, 1), (423, m1), (424, 1), (439, m1), (440, m1), (441, 1), (456, m1), (457, 1), (476, m1), (477, m1), (478, 1), (484, 1), (492, m1)], [(358, 1), (359, m1), (360, 1), (380, m1), (381, m1), (382, 1), (394, m1), (396, 1), (419, m1), (420, m1), (421, 1), (438, 1), (453, m1), (454, 1)], [(454, m1), (455, 1), (464, m1), (474, 1), (475, 1), (482, m1), (483, 1), (491, m1), (493, 1), (504, m1), (505, m1), (506, 1), (512, 1)], [(395, 1), (396, m1), (409, 1), (420, 1), (421, m1), (423, 1), (438, m1), (439, 1), (455, m1), (456, 1), (474, m1), (475, m1), (476, 1), (483, m1)], [(393, m1), (394, 1), (408, m1), (417, 1), (418, m1), (419, 1), (452, m1), (453, 1), (463, m1), (464, 1), (471, m1), (473, m1), (481, 1)], [(471, 1), (472, m1), (473, 1), (480, m1), (481, m1), (482, 1), (490, m1), (491, 1), (501, m1), (502, m1), (503, 1), (511, 1), (518, m1)],
   [(436, m1), (437, 1), (449, m1), (451, 1), (461, m1), (466, 1), (467, m1), (468, 1), (485, m1), (486, 1), (487, m1), (488, 1), (495, 1), (497, m1)], [(509, m1), (510, 1), (517, m1), (518, 1), (519, 1), (525, m1), (526, 1), (527, 1), (535, m1), (536, m1), (537, 1), (538, 1), (541, m1), (549, m1)], [(390, m1), (391, 1), (407, m1), (415, 1), (416, m1), (418, 1), (450, m1), (452, 1), (462, m1), (463, 1), (469, m1), (470, m1), (472, 1), (480, 1)], [(450, 1), (451, m1), (462, 1), (468, m1), (469, 1), (470, 1), (488, m1), (489, 1), (495, m1), (496, 1), (498, m1), (499, m1), (500, 1), (508, m1)], [(376, m1), (377, 1), (388, m1), (389, 1), (406, m1), (412, 1), (413, m1), (414, 1), (446, m1), (447, 1), (448, m1), (449, 1), (461, 1), (466, m1)], [(352, 1), (353, m1), (354, 1), (377, m1), (378, m1), (379, 1), (389, m1), (407, 1), (414, m1), (415, m1), (416, 1), (436, 1), (437, m1)], [(514, 1), (515, m1), (516, m1), (517, 1), (523, 1), (524, m1), (525, 1), (531, m1), (533, 1), (534, m1), (535, 1), (541, 1), (548, m1)], [(486, m1), (487, 1), (494, m1), (497, 1), (498, 1), (507, m1), (508, 1), (513, m1), (515, 1), (522, m1), (523, m1), (524, 1), (530, 1)],
   [(558, m1), (559, 1), (563, m1), (565, m1), (566, 1), (567, 1), (573, m1), (574, 1), (579, m1), (581, 1), (588, m1), (589, m1), (590, 1), (595, 1)], [(533, m1), (534, 1), (540, m1), (547, m1), (548, 1), (550, 1), (553, m1), (554, 1), (560, m1), (561, 1), (568, m1), (569, m1), (570, 1), (575, 1)], [(520, 1), (521, m1), (522, 1), (528, m1), (530, m1), (531, 1), (532, m1), (540, 1), (544, m1), (545, m1), (546, 1), (551, 1), (552, m1)], [(545, 1), (546, m1), (547, 1), (551, m1), (552, 1), (553, 1), (559, m1), (560, 1), (566, m1), (567, m1), (568, 1), (574, m1), (580, m1), (582, 1)], [(556, m1), (557, 1), (562, m1), (564, 1), (565, 1), (572, m1), (573, 1), (578, m1), (579, 1), (585, m1), (586, m1), (587, 1), (594, 1)], [(528, 1), (529, m1), (532, 1), (539, m1), (542, 1), (543, m1), (544, 1), (555, m1), (556, 1), (557, m1), (558, 1), (563, 1), (564, m1)], [(569, 1), (570, m1), (571, 1), (575, m1), (576, m1), (577, 1), (583, m1), (584, 1), (591, m1), (592, m1), (593, 1), (597, 1), (600, m1)], [(580, 1), (581, m1), (582, m1), (583, 1), (589, 1), (590, m1), (591, 1), (596, m1), (598, 1), (599, m1), (600, 1), (601, 1), (602, m1)],
   [(51, 1), (52, m1), (53, 1), (60, m1), (61, m1), (62, 1), (74, m1), (81, 1), (94, m1), (95, m1), (96, 1), (104, 1), (105, m1)], [(75, m1), (76, 1), (81, m1), (95, 1), (96, m1), (97, 1), (116, m1), (118, 1), (123, m1), (124, 1), (138, m1), (140, m1), (149, 1)], [(114, m1), (115, 1), (122, m1), (133, 1), (134, m1), (135, 1), (158, m1), (159, 1), (165, m1), (166, 1), (177, m1), (179, m1), (196, 1)], [(294, 1), (295, m1), (296, 1), (316, m1), (317, m1), (318, 1), (332, m1), (333, 1), (357, m1), (358, m1), (359, 1), (380, 1), (392, m1), (393, 1)], [(329, 1), (330, m1), (331, m1), (332, 1), (355, 1), (356, m1), (357, 1), (379, m1), (390, 1), (391, m1), (392, 1), (408, 1), (417, m1)]]

/-- `delta^1 alpha = 0` sobre las 77 caras del anillo. -/
theorem delta_cero : delta alpha filas = filas.map (fun _ => (0 : Int)) := by
  decide

/-- El generador tiene periodo 1: `alpha` es su cociclo dual. -/
theorem periodo : punto alpha zgen = 1 := by
  decide

/-- La componente exterior tiene periodo -1. -/
theorem periodo_ext : punto alpha zext = m1 := by
  decide

/-- La componente interior (la cavidad de 10 aristas) tiene periodo 1. -/
theorem periodo_int : punto alpha zint = 1 := by
  decide

/-- El generador no es borde: la cavidad no se puede rellenar. -/
theorem no_relleno : ¬ ∃ w, comb filas w = zgen := by
  apply obstruccion filas alpha zgen delta_cero
  decide

#print axioms punto_append
#print axioms punto_escala
#print axioms stokes
#print axioms obstruccion
#print axioms delta_cero
#print axioms periodo
#print axioms periodo_ext
#print axioms periodo_int
#print axioms no_relleno

end CohomologiaH17
