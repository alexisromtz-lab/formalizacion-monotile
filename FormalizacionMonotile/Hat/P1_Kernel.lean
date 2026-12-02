import FormalizacionMonotile.Hat.P0

/-! # P1 — la misma disjuncion, decidida solo por el kernel

Los 77 sombreros de media escala de P0, en coordenadas enteras, con interiores
disjuntos dos a dos. A diferencia de `Hat.P0`, aqui no se usa `native_decide`:
`#print axioms` no debe mostrar ningun axioma de compilacion.

Coordenadas: si P0 guarda el vertice como (xu, xv, yu, yv) escalado por 52, P1
usa X = 2*xu, Y = 2*yv. `Cero` demuestra que xv = 0 e y.u = 0 para todo vertice,
asi que (X, Y) no pierde informacion, y `Mapeo` demuestra que la lista de
vertices es exactamente esa imagen.

En (X, Y) el producto cruz es un determinante entero. Su signo coincide con el
del cruz cartesiano porque X = 104*x e Y = 104*y/sqrt3 son reescalas positivas
fijas: el area queda multiplicada por una constante positiva.
-/

namespace HatP1

structure Pt where
  x : Int
  y : Int
deriving DecidableEq, Repr

def P (x y : Int) : Pt := ⟨x, y⟩

def cross (o a b : Pt) : Int :=
  (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)

def properCross (a b c d : Pt) : Bool :=
  let s1 := (cross a b c).sign
  let s2 := (cross a b d).sign
  let s3 := (cross c d a).sign
  let s4 := (cross c d b).sign
  s1 * s2 < 0 && s3 * s4 < 0

/-- Aristas de un poligono cerrado. `first` y `prev` se hilan para no perder la
arista de cierre al agotar la lista (perderla deja el area y el winding sobre una
cadena abierta, y el certificado se vuelve falso en silencio). -/
def edgesGo (first prev : Pt) : List Pt → List (Pt × Pt)
  | [] => [(prev, first)]
  | q :: rest => (prev, q) :: edgesGo first q rest

def edgesOf (l : List Pt) : List (Pt × Pt) :=
  match l with
  | [] => []
  | p :: rest => edgesGo p p rest

def origin : Pt := ⟨0, 0⟩

def area2 (l : List Pt) : Int :=
  (edgesOf l).foldl (fun acc e => acc + cross origin e.1 e.2) 0

def windStep (p : Pt) (e : Pt × Pt) : Int :=
  if e.1.y - p.y ≤ 0 then
    (if e.2.y - p.y > 0 then (if (cross e.1 e.2 p).sign > 0 then 1 else 0) else 0)
  else
    (if e.2.y - p.y ≤ 0 then (if (cross e.1 e.2 p).sign < 0 then -1 else 0) else 0)

def inside (p : Pt) (l : List Pt) : Bool :=
  (edgesOf l).foldl (fun acc e => acc + windStep p e) 0 != 0

structure Box where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int

def bbox (l : List Pt) : Box :=
  match l with
  | [] => ⟨0, 0, 0, 0⟩
  | p :: rest =>
    rest.foldl
      (fun (b : Box) q =>
        { x0 := if q.x < b.x0 then q.x else b.x0
          x1 := if b.x1 < q.x then q.x else b.x1
          y0 := if q.y < b.y0 then q.y else b.y0
          y1 := if b.y1 < q.y then q.y else b.y1 })
      { x0 := p.x, x1 := p.x, y0 := p.y, y1 := p.y }

structure Tile where
  verts : List Pt
  wit : Pt
deriving DecidableEq, Repr

def selfOK (t : Tile) : Bool :=
  decide (t.verts.length >= 3) && (area2 t.verts != 0) && inside t.wit t.verts

def pairOK (t s : Tile) : Bool :=
  let A := bbox t.verts
  let B := bbox s.verts
  if A.x1 < B.x0 || B.x1 < A.x0 || A.y1 < B.y0 || B.y1 < A.y0 then true
  else
    (edgesOf t.verts).all (fun e1 =>
      (edgesOf s.verts).all (fun e2 => properCross e1.1 e1.2 e2.1 e2.2 == false))
    && (inside t.wit s.verts == false) && (inside s.wit t.verts == false)



def t0 : Tile := {
  verts := [
      P (104) (104),
      P (104) (156),
      P (52) (156),
      P (0) (104),
      P (26) (78),
      P (-52) (52),
      P (-52) (0),
      P (0) (0),
      P (26) (26),
      P (104) (0),
      P (182) (26),
      P (156) (52),
      P (182) (78)]
  wit := P (64) (64) }
def t1 : Tile := {
  verts := [
      P (416) (104),
      P (416) (156),
      P (364) (156),
      P (312) (104),
      P (338) (78),
      P (260) (52),
      P (260) (0),
      P (312) (0),
      P (338) (26),
      P (416) (0),
      P (494) (26),
      P (468) (52),
      P (494) (78)]
  wit := P (376) (64) }
def t2 : Tile := {
  verts := [
      P (260) (156),
      P (338) (130),
      P (364) (156),
      P (312) (208),
      P (260) (208),
      P (260) (260),
      P (182) (286),
      P (156) (260),
      P (182) (234),
      P (104) (208),
      P (104) (156),
      P (156) (156),
      P (182) (130)]
  wit := P (220) (196) }
def t3 : Tile := {
  verts := [
      P (260) (52),
      P (260) (0),
      P (208) (0),
      P (156) (52),
      P (182) (78),
      P (104) (104),
      P (104) (156),
      P (156) (156),
      P (182) (130),
      P (260) (156),
      P (338) (130),
      P (312) (104),
      P (338) (78)]
  wit := P (220) (92) }
def t4 : Tile := {
  verts := [
      P (260) (-52),
      P (182) (-78),
      P (208) (-104),
      P (312) (-104),
      P (338) (-78),
      P (416) (-104),
      P (494) (-78),
      P (468) (-52),
      P (416) (-52),
      P (416) (0),
      P (338) (26),
      P (312) (0),
      P (260) (0)]
  wit := P (340) (-52) }
def t5 : Tile := {
  verts := [
      P (104) (0),
      P (26) (26),
      P (0) (0),
      P (52) (-52),
      P (104) (-52),
      P (104) (-104),
      P (182) (-130),
      P (208) (-104),
      P (182) (-78),
      P (260) (-52),
      P (260) (0),
      P (208) (0),
      P (182) (26)]
  wit := P (144) (-40) }
def t6 : Tile := {
  verts := [
      P (260) (-260),
      P (182) (-234),
      P (156) (-260),
      P (208) (-312),
      P (260) (-312),
      P (260) (-364),
      P (338) (-390),
      P (364) (-364),
      P (338) (-338),
      P (416) (-312),
      P (416) (-260),
      P (364) (-260),
      P (338) (-234)]
  wit := P (300) (-300) }
def t7 : Tile := {
  verts := [
      P (416) (-104),
      P (338) (-78),
      P (312) (-104),
      P (364) (-156),
      P (416) (-156),
      P (416) (-208),
      P (494) (-234),
      P (520) (-208),
      P (494) (-182),
      P (572) (-156),
      P (572) (-104),
      P (520) (-104),
      P (494) (-78)]
  wit := P (456) (-144) }
def t8 : Tile := {
  verts := [
      P (260) (-156),
      P (338) (-130),
      P (312) (-104),
      P (208) (-104),
      P (182) (-130),
      P (104) (-104),
      P (26) (-130),
      P (52) (-156),
      P (104) (-156),
      P (104) (-208),
      P (182) (-234),
      P (208) (-208),
      P (260) (-208)]
  wit := P (180) (-156) }
def t9 : Tile := {
  verts := [
      P (416) (-208),
      P (494) (-234),
      P (468) (-260),
      P (364) (-260),
      P (338) (-234),
      P (260) (-260),
      P (182) (-234),
      P (208) (-208),
      P (260) (-208),
      P (260) (-156),
      P (338) (-130),
      P (364) (-156),
      P (416) (-156)]
  wit := P (336) (-208) }
def t10 : Tile := {
  verts := [
      P (572) (-260),
      P (572) (-312),
      P (624) (-312),
      P (676) (-260),
      P (650) (-234),
      P (728) (-208),
      P (728) (-156),
      P (676) (-156),
      P (650) (-182),
      P (572) (-156),
      P (494) (-182),
      P (520) (-208),
      P (494) (-234)]
  wit := P (612) (-220) }
def t11 : Tile := {
  verts := [
      P (416) (-312),
      P (338) (-338),
      P (364) (-364),
      P (468) (-364),
      P (494) (-338),
      P (572) (-364),
      P (650) (-338),
      P (624) (-312),
      P (572) (-312),
      P (572) (-260),
      P (494) (-234),
      P (468) (-260),
      P (416) (-260)]
  wit := P (496) (-312) }
def t12 : Tile := {
  verts := [
      P (884) (-364),
      P (806) (-390),
      P (832) (-416),
      P (936) (-416),
      P (962) (-390),
      P (1040) (-416),
      P (1118) (-390),
      P (1092) (-364),
      P (1040) (-364),
      P (1040) (-312),
      P (962) (-286),
      P (936) (-312),
      P (884) (-312)]
  wit := P (964) (-364) }
def t13 : Tile := {
  verts := [
      P (728) (-208),
      P (650) (-234),
      P (676) (-260),
      P (780) (-260),
      P (806) (-234),
      P (884) (-260),
      P (962) (-234),
      P (936) (-208),
      P (884) (-208),
      P (884) (-156),
      P (806) (-130),
      P (780) (-156),
      P (728) (-156)]
  wit := P (808) (-208) }
def t14 : Tile := {
  verts := [
      P (728) (-312),
      P (728) (-260),
      P (676) (-260),
      P (624) (-312),
      P (650) (-338),
      P (572) (-364),
      P (572) (-416),
      P (624) (-416),
      P (650) (-390),
      P (728) (-416),
      P (806) (-390),
      P (780) (-364),
      P (806) (-338)]
  wit := P (688) (-352) }
def t15 : Tile := {
  verts := [
      P (884) (-260),
      P (962) (-234),
      P (988) (-260),
      P (936) (-312),
      P (884) (-312),
      P (884) (-364),
      P (806) (-390),
      P (780) (-364),
      P (806) (-338),
      P (728) (-312),
      P (728) (-260),
      P (780) (-260),
      P (806) (-234)]
  wit := P (844) (-300) }
def t16 : Tile := {
  verts := [
      P (884) (-468),
      P (806) (-494),
      P (832) (-520),
      P (936) (-520),
      P (962) (-494),
      P (1040) (-520),
      P (1118) (-494),
      P (1092) (-468),
      P (1040) (-468),
      P (1040) (-416),
      P (962) (-390),
      P (936) (-416),
      P (884) (-416)]
  wit := P (964) (-468) }
def t17 : Tile := {
  verts := [
      P (728) (-416),
      P (650) (-390),
      P (624) (-416),
      P (676) (-468),
      P (728) (-468),
      P (728) (-520),
      P (806) (-546),
      P (832) (-520),
      P (806) (-494),
      P (884) (-468),
      P (884) (-416),
      P (832) (-416),
      P (806) (-390)]
  wit := P (768) (-456) }
def t18 : Tile := {
  verts := [
      P (-52) (156),
      P (-52) (208),
      P (-104) (208),
      P (-156) (156),
      P (-130) (130),
      P (-208) (104),
      P (-208) (52),
      P (-156) (52),
      P (-130) (78),
      P (-52) (52),
      P (26) (78),
      P (0) (104),
      P (26) (130)]
  wit := P (-92) (116) }
def t19 : Tile := {
  verts := [
      P (104) (208),
      P (182) (234),
      P (156) (260),
      P (52) (260),
      P (26) (234),
      P (-52) (260),
      P (-130) (234),
      P (-104) (208),
      P (-52) (208),
      P (-52) (156),
      P (26) (130),
      P (52) (156),
      P (104) (156)]
  wit := P (24) (208) }
def t20 : Tile := {
  verts := [
      P (104) (-312),
      P (26) (-286),
      P (0) (-312),
      P (52) (-364),
      P (104) (-364),
      P (104) (-416),
      P (182) (-442),
      P (208) (-416),
      P (182) (-390),
      P (260) (-364),
      P (260) (-312),
      P (208) (-312),
      P (182) (-286)]
  wit := P (144) (-352) }
def t21 : Tile := {
  verts := [
      P (104) (-208),
      P (104) (-156),
      P (52) (-156),
      P (0) (-208),
      P (26) (-234),
      P (-52) (-260),
      P (-52) (-312),
      P (0) (-312),
      P (26) (-286),
      P (104) (-312),
      P (182) (-286),
      P (156) (-260),
      P (182) (-234)]
  wit := P (64) (-248) }
def t22 : Tile := {
  verts := [
      P (728) (-104),
      P (650) (-130),
      P (676) (-156),
      P (780) (-156),
      P (806) (-130),
      P (884) (-156),
      P (962) (-130),
      P (936) (-104),
      P (884) (-104),
      P (884) (-52),
      P (806) (-26),
      P (780) (-52),
      P (728) (-52)]
  wit := P (808) (-104) }
def t23 : Tile := {
  verts := [
      P (572) (-52),
      P (494) (-26),
      P (468) (-52),
      P (520) (-104),
      P (572) (-104),
      P (572) (-156),
      P (650) (-182),
      P (676) (-156),
      P (650) (-130),
      P (728) (-104),
      P (728) (-52),
      P (676) (-52),
      P (650) (-26)]
  wit := P (612) (-92) }
def t24 : Tile := {
  verts := [
      P (572) (52),
      P (572) (104),
      P (520) (104),
      P (468) (52),
      P (494) (26),
      P (416) (0),
      P (416) (-52),
      P (468) (-52),
      P (494) (-26),
      P (572) (-52),
      P (650) (-26),
      P (624) (0),
      P (650) (26)]
  wit := P (532) (12) }
def t25 : Tile := {
  verts := [
      P (884) (52),
      P (884) (104),
      P (832) (104),
      P (780) (52),
      P (806) (26),
      P (728) (0),
      P (728) (-52),
      P (780) (-52),
      P (806) (-26),
      P (884) (-52),
      P (962) (-26),
      P (936) (0),
      P (962) (26)]
  wit := P (844) (12) }
def t26 : Tile := {
  verts := [
      P (728) (104),
      P (806) (78),
      P (832) (104),
      P (780) (156),
      P (728) (156),
      P (728) (208),
      P (650) (234),
      P (624) (208),
      P (650) (182),
      P (572) (156),
      P (572) (104),
      P (624) (104),
      P (650) (78)]
  wit := P (688) (144) }
def t27 : Tile := {
  verts := [
      P (728) (0),
      P (728) (-52),
      P (676) (-52),
      P (624) (0),
      P (650) (26),
      P (572) (52),
      P (572) (104),
      P (624) (104),
      P (650) (78),
      P (728) (104),
      P (806) (78),
      P (780) (52),
      P (806) (26)]
  wit := P (688) (40) }
def t28 : Tile := {
  verts := [
      P (884) (156),
      P (806) (182),
      P (780) (156),
      P (832) (104),
      P (884) (104),
      P (884) (52),
      P (962) (26),
      P (988) (52),
      P (962) (78),
      P (1040) (104),
      P (1040) (156),
      P (988) (156),
      P (962) (182)]
  wit := P (924) (116) }
def t29 : Tile := {
  verts := [
      P (884) (260),
      P (884) (312),
      P (832) (312),
      P (780) (260),
      P (806) (234),
      P (728) (208),
      P (728) (156),
      P (780) (156),
      P (806) (182),
      P (884) (156),
      P (962) (182),
      P (936) (208),
      P (962) (234)]
  wit := P (844) (220) }
def t30 : Tile := {
  verts := [
      P (1040) (312),
      P (1118) (338),
      P (1092) (364),
      P (988) (364),
      P (962) (338),
      P (884) (364),
      P (806) (338),
      P (832) (312),
      P (884) (312),
      P (884) (260),
      P (962) (234),
      P (988) (260),
      P (1040) (260)]
  wit := P (960) (312) }
def t31 : Tile := {
  verts := [
      P (1196) (156),
      P (1274) (182),
      P (1248) (208),
      P (1144) (208),
      P (1118) (182),
      P (1040) (208),
      P (962) (182),
      P (988) (156),
      P (1040) (156),
      P (1040) (104),
      P (1118) (78),
      P (1144) (104),
      P (1196) (104)]
  wit := P (1116) (156) }
def t32 : Tile := {
  verts := [
      P (1196) (260),
      P (1196) (208),
      P (1248) (208),
      P (1300) (260),
      P (1274) (286),
      P (1352) (312),
      P (1352) (364),
      P (1300) (364),
      P (1274) (338),
      P (1196) (364),
      P (1118) (338),
      P (1144) (312),
      P (1118) (286)]
  wit := P (1236) (300) }
def t33 : Tile := {
  verts := [
      P (1040) (208),
      P (962) (182),
      P (936) (208),
      P (988) (260),
      P (1040) (260),
      P (1040) (312),
      P (1118) (338),
      P (1144) (312),
      P (1118) (286),
      P (1196) (260),
      P (1196) (208),
      P (1144) (208),
      P (1118) (182)]
  wit := P (1080) (248) }
def t34 : Tile := {
  verts := [
      P (1040) (416),
      P (1118) (442),
      P (1092) (468),
      P (988) (468),
      P (962) (442),
      P (884) (468),
      P (806) (442),
      P (832) (416),
      P (884) (416),
      P (884) (364),
      P (962) (338),
      P (988) (364),
      P (1040) (364)]
  wit := P (960) (416) }
def t35 : Tile := {
  verts := [
      P (1196) (364),
      P (1274) (338),
      P (1300) (364),
      P (1248) (416),
      P (1196) (416),
      P (1196) (468),
      P (1118) (494),
      P (1092) (468),
      P (1118) (442),
      P (1040) (416),
      P (1040) (364),
      P (1092) (364),
      P (1118) (338)]
  wit := P (1156) (404) }
def t36 : Tile := {
  verts := [
      P (1040) (624),
      P (1118) (598),
      P (1144) (624),
      P (1092) (676),
      P (1040) (676),
      P (1040) (728),
      P (962) (754),
      P (936) (728),
      P (962) (702),
      P (884) (676),
      P (884) (624),
      P (936) (624),
      P (962) (598)]
  wit := P (1000) (664) }
def t37 : Tile := {
  verts := [
      P (884) (468),
      P (962) (442),
      P (988) (468),
      P (936) (520),
      P (884) (520),
      P (884) (572),
      P (806) (598),
      P (780) (572),
      P (806) (546),
      P (728) (520),
      P (728) (468),
      P (780) (468),
      P (806) (442)]
  wit := P (844) (508) }
def t38 : Tile := {
  verts := [
      P (1040) (520),
      P (962) (494),
      P (988) (468),
      P (1092) (468),
      P (1118) (494),
      P (1196) (468),
      P (1274) (494),
      P (1248) (520),
      P (1196) (520),
      P (1196) (572),
      P (1118) (598),
      P (1092) (572),
      P (1040) (572)]
  wit := P (1120) (520) }
def t39 : Tile := {
  verts := [
      P (884) (572),
      P (806) (598),
      P (832) (624),
      P (936) (624),
      P (962) (598),
      P (1040) (624),
      P (1118) (598),
      P (1092) (572),
      P (1040) (572),
      P (1040) (520),
      P (962) (494),
      P (936) (520),
      P (884) (520)]
  wit := P (964) (572) }
def t40 : Tile := {
  verts := [
      P (728) (624),
      P (728) (676),
      P (676) (676),
      P (624) (624),
      P (650) (598),
      P (572) (572),
      P (572) (520),
      P (624) (520),
      P (650) (546),
      P (728) (520),
      P (806) (546),
      P (780) (572),
      P (806) (598)]
  wit := P (688) (584) }
def t41 : Tile := {
  verts := [
      P (884) (676),
      P (962) (702),
      P (936) (728),
      P (832) (728),
      P (806) (702),
      P (728) (728),
      P (650) (702),
      P (676) (676),
      P (728) (676),
      P (728) (624),
      P (806) (598),
      P (832) (624),
      P (884) (624)]
  wit := P (804) (676) }
def t42 : Tile := {
  verts := [
      P (728) (416),
      P (806) (390),
      P (832) (416),
      P (780) (468),
      P (728) (468),
      P (728) (520),
      P (650) (546),
      P (624) (520),
      P (650) (494),
      P (572) (468),
      P (572) (416),
      P (624) (416),
      P (650) (390)]
  wit := P (688) (456) }
def t43 : Tile := {
  verts := [
      P (728) (312),
      P (728) (260),
      P (780) (260),
      P (832) (312),
      P (806) (338),
      P (884) (364),
      P (884) (416),
      P (832) (416),
      P (806) (390),
      P (728) (416),
      P (650) (390),
      P (676) (364),
      P (650) (338)]
  wit := P (768) (352) }
def t44 : Tile := {
  verts := [
      P (572) (364),
      P (650) (338),
      P (676) (364),
      P (624) (416),
      P (572) (416),
      P (572) (468),
      P (494) (494),
      P (468) (468),
      P (494) (442),
      P (416) (416),
      P (416) (364),
      P (468) (364),
      P (494) (338)]
  wit := P (532) (404) }
def t45 : Tile := {
  verts := [
      P (416) (208),
      P (494) (182),
      P (520) (208),
      P (468) (260),
      P (416) (260),
      P (416) (312),
      P (338) (338),
      P (312) (312),
      P (338) (286),
      P (260) (260),
      P (260) (208),
      P (312) (208),
      P (338) (182)]
  wit := P (376) (248) }
def t46 : Tile := {
  verts := [
      P (572) (260),
      P (494) (234),
      P (520) (208),
      P (624) (208),
      P (650) (234),
      P (728) (208),
      P (806) (234),
      P (780) (260),
      P (728) (260),
      P (728) (312),
      P (650) (338),
      P (624) (312),
      P (572) (312)]
  wit := P (652) (260) }
def t47 : Tile := {
  verts := [
      P (416) (312),
      P (338) (338),
      P (364) (364),
      P (468) (364),
      P (494) (338),
      P (572) (364),
      P (650) (338),
      P (624) (312),
      P (572) (312),
      P (572) (260),
      P (494) (234),
      P (468) (260),
      P (416) (260)]
  wit := P (496) (312) }
def t48 : Tile := {
  verts := [
      P (1040) (0),
      P (1040) (52),
      P (988) (52),
      P (936) (0),
      P (962) (-26),
      P (884) (-52),
      P (884) (-104),
      P (936) (-104),
      P (962) (-78),
      P (1040) (-104),
      P (1118) (-78),
      P (1092) (-52),
      P (1118) (-26)]
  wit := P (1000) (-40) }
def t49 : Tile := {
  verts := [
      P (1196) (52),
      P (1274) (78),
      P (1248) (104),
      P (1144) (104),
      P (1118) (78),
      P (1040) (104),
      P (962) (78),
      P (988) (52),
      P (1040) (52),
      P (1040) (0),
      P (1118) (-26),
      P (1144) (0),
      P (1196) (0)]
  wit := P (1116) (52) }
def t50 : Tile := {
  verts := [
      P (1352) (0),
      P (1430) (-26),
      P (1456) (0),
      P (1404) (52),
      P (1352) (52),
      P (1352) (104),
      P (1274) (130),
      P (1248) (104),
      P (1274) (78),
      P (1196) (52),
      P (1196) (0),
      P (1248) (0),
      P (1274) (-26)]
  wit := P (1312) (40) }
def t51 : Tile := {
  verts := [
      P (1196) (-156),
      P (1274) (-182),
      P (1300) (-156),
      P (1248) (-104),
      P (1196) (-104),
      P (1196) (-52),
      P (1118) (-26),
      P (1092) (-52),
      P (1118) (-78),
      P (1040) (-104),
      P (1040) (-156),
      P (1092) (-156),
      P (1118) (-182)]
  wit := P (1156) (-116) }
def t52 : Tile := {
  verts := [
      P (1352) (-104),
      P (1274) (-130),
      P (1300) (-156),
      P (1404) (-156),
      P (1430) (-130),
      P (1508) (-156),
      P (1586) (-130),
      P (1560) (-104),
      P (1508) (-104),
      P (1508) (-52),
      P (1430) (-26),
      P (1404) (-52),
      P (1352) (-52)]
  wit := P (1432) (-104) }
def t53 : Tile := {
  verts := [
      P (1196) (-52),
      P (1118) (-26),
      P (1144) (0),
      P (1248) (0),
      P (1274) (-26),
      P (1352) (0),
      P (1430) (-26),
      P (1404) (-52),
      P (1352) (-52),
      P (1352) (-104),
      P (1274) (-130),
      P (1248) (-104),
      P (1196) (-104)]
  wit := P (1276) (-52) }
def t54 : Tile := {
  verts := [
      P (1352) (-208),
      P (1430) (-182),
      P (1404) (-156),
      P (1300) (-156),
      P (1274) (-182),
      P (1196) (-156),
      P (1118) (-182),
      P (1144) (-208),
      P (1196) (-208),
      P (1196) (-260),
      P (1274) (-286),
      P (1300) (-260),
      P (1352) (-260)]
  wit := P (1272) (-208) }
def t55 : Tile := {
  verts := [
      P (1508) (-260),
      P (1586) (-286),
      P (1612) (-260),
      P (1560) (-208),
      P (1508) (-208),
      P (1508) (-156),
      P (1430) (-130),
      P (1404) (-156),
      P (1430) (-182),
      P (1352) (-208),
      P (1352) (-260),
      P (1404) (-260),
      P (1430) (-286)]
  wit := P (1468) (-220) }
def t56 : Tile := {
  verts := [
      P (1352) (-416),
      P (1274) (-390),
      P (1248) (-416),
      P (1300) (-468),
      P (1352) (-468),
      P (1352) (-520),
      P (1430) (-546),
      P (1456) (-520),
      P (1430) (-494),
      P (1508) (-468),
      P (1508) (-416),
      P (1456) (-416),
      P (1430) (-390)]
  wit := P (1392) (-456) }
def t57 : Tile := {
  verts := [
      P (1508) (-260),
      P (1430) (-234),
      P (1404) (-260),
      P (1456) (-312),
      P (1508) (-312),
      P (1508) (-364),
      P (1586) (-390),
      P (1612) (-364),
      P (1586) (-338),
      P (1664) (-312),
      P (1664) (-260),
      P (1612) (-260),
      P (1586) (-234)]
  wit := P (1548) (-300) }
def t58 : Tile := {
  verts := [
      P (1352) (-312),
      P (1430) (-286),
      P (1404) (-260),
      P (1300) (-260),
      P (1274) (-286),
      P (1196) (-260),
      P (1118) (-286),
      P (1144) (-312),
      P (1196) (-312),
      P (1196) (-364),
      P (1274) (-390),
      P (1300) (-364),
      P (1352) (-364)]
  wit := P (1272) (-312) }
def t59 : Tile := {
  verts := [
      P (1508) (-364),
      P (1586) (-390),
      P (1560) (-416),
      P (1456) (-416),
      P (1430) (-390),
      P (1352) (-416),
      P (1274) (-390),
      P (1300) (-364),
      P (1352) (-364),
      P (1352) (-312),
      P (1430) (-286),
      P (1456) (-312),
      P (1508) (-312)]
  wit := P (1428) (-364) }
def t60 : Tile := {
  verts := [
      P (1196) (-468),
      P (1118) (-442),
      P (1092) (-468),
      P (1144) (-520),
      P (1196) (-520),
      P (1196) (-572),
      P (1274) (-598),
      P (1300) (-572),
      P (1274) (-546),
      P (1352) (-520),
      P (1352) (-468),
      P (1300) (-468),
      P (1274) (-442)]
  wit := P (1236) (-508) }
def t61 : Tile := {
  verts := [
      P (1196) (-364),
      P (1196) (-312),
      P (1144) (-312),
      P (1092) (-364),
      P (1118) (-390),
      P (1040) (-416),
      P (1040) (-468),
      P (1092) (-468),
      P (1118) (-442),
      P (1196) (-468),
      P (1274) (-442),
      P (1248) (-416),
      P (1274) (-390)]
  wit := P (1156) (-404) }
def t62 : Tile := {
  verts := [
      P (1664) (-416),
      P (1664) (-468),
      P (1716) (-468),
      P (1768) (-416),
      P (1742) (-390),
      P (1820) (-364),
      P (1820) (-312),
      P (1768) (-312),
      P (1742) (-338),
      P (1664) (-312),
      P (1586) (-338),
      P (1612) (-364),
      P (1586) (-390)]
  wit := P (1704) (-376) }
def t63 : Tile := {
  verts := [
      P (1508) (-468),
      P (1430) (-494),
      P (1456) (-520),
      P (1560) (-520),
      P (1586) (-494),
      P (1664) (-520),
      P (1742) (-494),
      P (1716) (-468),
      P (1664) (-468),
      P (1664) (-416),
      P (1586) (-390),
      P (1560) (-416),
      P (1508) (-416)]
  wit := P (1588) (-468) }
def t64 : Tile := {
  verts := [
      P (1976) (-520),
      P (1898) (-546),
      P (1924) (-572),
      P (2028) (-572),
      P (2054) (-546),
      P (2132) (-572),
      P (2210) (-546),
      P (2184) (-520),
      P (2132) (-520),
      P (2132) (-468),
      P (2054) (-442),
      P (2028) (-468),
      P (1976) (-468)]
  wit := P (2056) (-520) }
def t65 : Tile := {
  verts := [
      P (1820) (-364),
      P (1742) (-390),
      P (1768) (-416),
      P (1872) (-416),
      P (1898) (-390),
      P (1976) (-416),
      P (2054) (-390),
      P (2028) (-364),
      P (1976) (-364),
      P (1976) (-312),
      P (1898) (-286),
      P (1872) (-312),
      P (1820) (-312)]
  wit := P (1900) (-364) }
def t66 : Tile := {
  verts := [
      P (1820) (-468),
      P (1820) (-416),
      P (1768) (-416),
      P (1716) (-468),
      P (1742) (-494),
      P (1664) (-520),
      P (1664) (-572),
      P (1716) (-572),
      P (1742) (-546),
      P (1820) (-572),
      P (1898) (-546),
      P (1872) (-520),
      P (1898) (-494)]
  wit := P (1780) (-508) }
def t67 : Tile := {
  verts := [
      P (1976) (-416),
      P (2054) (-390),
      P (2080) (-416),
      P (2028) (-468),
      P (1976) (-468),
      P (1976) (-520),
      P (1898) (-546),
      P (1872) (-520),
      P (1898) (-494),
      P (1820) (-468),
      P (1820) (-416),
      P (1872) (-416),
      P (1898) (-390)]
  wit := P (1936) (-456) }
def t68 : Tile := {
  verts := [
      P (1976) (-624),
      P (1898) (-650),
      P (1924) (-676),
      P (2028) (-676),
      P (2054) (-650),
      P (2132) (-676),
      P (2210) (-650),
      P (2184) (-624),
      P (2132) (-624),
      P (2132) (-572),
      P (2054) (-546),
      P (2028) (-572),
      P (1976) (-572)]
  wit := P (2056) (-624) }
def t69 : Tile := {
  verts := [
      P (1820) (-572),
      P (1742) (-546),
      P (1716) (-572),
      P (1768) (-624),
      P (1820) (-624),
      P (1820) (-676),
      P (1898) (-702),
      P (1924) (-676),
      P (1898) (-650),
      P (1976) (-624),
      P (1976) (-572),
      P (1924) (-572),
      P (1898) (-546)]
  wit := P (1860) (-612) }
def t70 : Tile := {
  verts := [
      P (2132) (-364),
      P (2210) (-390),
      P (2236) (-364),
      P (2184) (-312),
      P (2132) (-312),
      P (2132) (-260),
      P (2054) (-234),
      P (2028) (-260),
      P (2054) (-286),
      P (1976) (-312),
      P (1976) (-364),
      P (2028) (-364),
      P (2054) (-390)]
  wit := P (2092) (-324) }
def t71 : Tile := {
  verts := [
      P (2132) (-468),
      P (2132) (-520),
      P (2184) (-520),
      P (2236) (-468),
      P (2210) (-442),
      P (2288) (-416),
      P (2288) (-364),
      P (2236) (-364),
      P (2210) (-390),
      P (2132) (-364),
      P (2054) (-390),
      P (2080) (-416),
      P (2054) (-442)]
  wit := P (2172) (-428) }
def t72 : Tile := {
  verts := [
      P (260) (364),
      P (260) (416),
      P (208) (416),
      P (156) (364),
      P (182) (338),
      P (104) (312),
      P (104) (260),
      P (156) (260),
      P (182) (286),
      P (260) (260),
      P (338) (286),
      P (312) (312),
      P (338) (338)]
  wit := P (220) (324) }
def t73 : Tile := {
  verts := [
      P (416) (416),
      P (494) (442),
      P (468) (468),
      P (364) (468),
      P (338) (442),
      P (260) (468),
      P (182) (442),
      P (208) (416),
      P (260) (416),
      P (260) (364),
      P (338) (338),
      P (364) (364),
      P (416) (364)]
  wit := P (336) (416) }
def t74 : Tile := {
  verts := [
      P (572) (156),
      P (650) (182),
      P (624) (208),
      P (520) (208),
      P (494) (182),
      P (416) (208),
      P (338) (182),
      P (364) (156),
      P (416) (156),
      P (416) (104),
      P (494) (78),
      P (520) (104),
      P (572) (104)]
  wit := P (492) (156) }
def t75 : Tile := {
  verts := [
      P (1040) (-208),
      P (1118) (-234),
      P (1144) (-208),
      P (1092) (-156),
      P (1040) (-156),
      P (1040) (-104),
      P (962) (-78),
      P (936) (-104),
      P (962) (-130),
      P (884) (-156),
      P (884) (-208),
      P (936) (-208),
      P (962) (-234)]
  wit := P (1000) (-168) }
def t76 : Tile := {
  verts := [
      P (1040) (-312),
      P (1040) (-364),
      P (1092) (-364),
      P (1144) (-312),
      P (1118) (-286),
      P (1196) (-260),
      P (1196) (-208),
      P (1144) (-208),
      P (1118) (-234),
      P (1040) (-208),
      P (962) (-234),
      P (988) (-260),
      P (962) (-286)]
  wit := P (1080) (-272) }

def tilesL : List Tile := [
  t0,
  t1,
  t2,
  t3,
  t4,
  t5,
  t6,
  t7,
  t8,
  t9,
  t10,
  t11,
  t12,
  t13,
  t14,
  t15,
  t16,
  t17,
  t18,
  t19,
  t20,
  t21,
  t22,
  t23,
  t24,
  t25,
  t26,
  t27,
  t28,
  t29,
  t30,
  t31,
  t32,
  t33,
  t34,
  t35,
  t36,
  t37,
  t38,
  t39,
  t40,
  t41,
  t42,
  t43,
  t44,
  t45,
  t46,
  t47,
  t48,
  t49,
  t50,
  t51,
  t52,
  t53,
  t54,
  t55,
  t56,
  t57,
  t58,
  t59,
  t60,
  t61,
  t62,
  t63,
  t64,
  t65,
  t66,
  t67,
  t68,
  t69,
  t70,
  t71,
  t72,
  t73,
  t74,
  t75,
  t76]

/-- Puente con P0: (X, Y) = (2*xu, 2*yv), sin perdida de informacion. -/
def toXY (p : HatP0.Pt) : Pt := ⟨2 * p.x.u, 2 * p.y.v⟩

def Mapeo : Prop :=
  (HatP0.tiles.map (fun t => t.verts.map toXY)) =
    (tilesL.map (fun t => t.verts))
theorem mapeo : Mapeo := by unfold Mapeo; decide

/-- Ningun vertice de P0 tiene componente sqrt3 en x ni racional en y. -/
def Cero : Prop :=
  (HatP0.tiles.all (fun t => t.verts.all (fun p => p.x.v == 0 && p.y.u == 0))) = true
theorem cero : Cero := by unfold Cero; decide

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

def Selfs : Prop := (
  selfOK t0 &&
  selfOK t1 &&
  selfOK t2 &&
  selfOK t3 &&
  selfOK t4 &&
  selfOK t5 &&
  selfOK t6 &&
  selfOK t7 &&
  selfOK t8 &&
  selfOK t9 &&
  selfOK t10 &&
  selfOK t11 &&
  selfOK t12 &&
  selfOK t13 &&
  selfOK t14 &&
  selfOK t15 &&
  selfOK t16 &&
  selfOK t17 &&
  selfOK t18 &&
  selfOK t19 &&
  selfOK t20 &&
  selfOK t21 &&
  selfOK t22 &&
  selfOK t23 &&
  selfOK t24 &&
  selfOK t25 &&
  selfOK t26 &&
  selfOK t27 &&
  selfOK t28 &&
  selfOK t29 &&
  selfOK t30 &&
  selfOK t31 &&
  selfOK t32 &&
  selfOK t33 &&
  selfOK t34 &&
  selfOK t35 &&
  selfOK t36 &&
  selfOK t37 &&
  selfOK t38 &&
  selfOK t39 &&
  selfOK t40 &&
  selfOK t41 &&
  selfOK t42 &&
  selfOK t43 &&
  selfOK t44 &&
  selfOK t45 &&
  selfOK t46 &&
  selfOK t47 &&
  selfOK t48 &&
  selfOK t49 &&
  selfOK t50 &&
  selfOK t51 &&
  selfOK t52 &&
  selfOK t53 &&
  selfOK t54 &&
  selfOK t55 &&
  selfOK t56 &&
  selfOK t57 &&
  selfOK t58 &&
  selfOK t59 &&
  selfOK t60 &&
  selfOK t61 &&
  selfOK t62 &&
  selfOK t63 &&
  selfOK t64 &&
  selfOK t65 &&
  selfOK t66 &&
  selfOK t67 &&
  selfOK t68 &&
  selfOK t69 &&
  selfOK t70 &&
  selfOK t71 &&
  selfOK t72 &&
  selfOK t73 &&
  selfOK t74 &&
  selfOK t75 &&
  selfOK t76) = true
theorem selfs : Selfs := by unfold Selfs; decide

def Q0 : Prop := (
  pairOK t0 t1 &&
  pairOK t0 t2 &&
  pairOK t0 t3 &&
  pairOK t0 t4 &&
  pairOK t0 t5 &&
  pairOK t0 t6 &&
  pairOK t0 t7 &&
  pairOK t0 t8 &&
  pairOK t0 t9 &&
  pairOK t0 t10 &&
  pairOK t0 t11 &&
  pairOK t0 t12 &&
  pairOK t0 t13 &&
  pairOK t0 t14 &&
  pairOK t0 t15 &&
  pairOK t0 t16 &&
  pairOK t0 t17 &&
  pairOK t0 t18 &&
  pairOK t0 t19 &&
  pairOK t0 t20 &&
  pairOK t0 t21 &&
  pairOK t0 t22 &&
  pairOK t0 t23 &&
  pairOK t0 t24 &&
  pairOK t0 t25 &&
  pairOK t0 t26 &&
  pairOK t0 t27 &&
  pairOK t0 t28 &&
  pairOK t0 t29 &&
  pairOK t0 t30 &&
  pairOK t0 t31 &&
  pairOK t0 t32 &&
  pairOK t0 t33 &&
  pairOK t0 t34 &&
  pairOK t0 t35 &&
  pairOK t0 t36 &&
  pairOK t0 t37 &&
  pairOK t0 t38 &&
  pairOK t0 t39 &&
  pairOK t0 t40 &&
  pairOK t0 t41 &&
  pairOK t0 t42 &&
  pairOK t0 t43 &&
  pairOK t0 t44 &&
  pairOK t0 t45 &&
  pairOK t0 t46 &&
  pairOK t0 t47 &&
  pairOK t0 t48 &&
  pairOK t0 t49 &&
  pairOK t0 t50 &&
  pairOK t0 t51 &&
  pairOK t0 t52 &&
  pairOK t0 t53 &&
  pairOK t0 t54 &&
  pairOK t0 t55 &&
  pairOK t0 t56 &&
  pairOK t0 t57 &&
  pairOK t0 t58 &&
  pairOK t0 t59 &&
  pairOK t0 t60 &&
  pairOK t0 t61 &&
  pairOK t0 t62 &&
  pairOK t0 t63 &&
  pairOK t0 t64) = true
theorem q0 : Q0 := by unfold Q0; decide
def Q1 : Prop := (
  pairOK t0 t65 &&
  pairOK t0 t66 &&
  pairOK t0 t67 &&
  pairOK t0 t68 &&
  pairOK t0 t69 &&
  pairOK t0 t70 &&
  pairOK t0 t71 &&
  pairOK t0 t72 &&
  pairOK t0 t73 &&
  pairOK t0 t74 &&
  pairOK t0 t75 &&
  pairOK t0 t76 &&
  pairOK t1 t2 &&
  pairOK t1 t3 &&
  pairOK t1 t4 &&
  pairOK t1 t5 &&
  pairOK t1 t6 &&
  pairOK t1 t7 &&
  pairOK t1 t8 &&
  pairOK t1 t9 &&
  pairOK t1 t10 &&
  pairOK t1 t11 &&
  pairOK t1 t12 &&
  pairOK t1 t13 &&
  pairOK t1 t14 &&
  pairOK t1 t15 &&
  pairOK t1 t16 &&
  pairOK t1 t17 &&
  pairOK t1 t18 &&
  pairOK t1 t19 &&
  pairOK t1 t20 &&
  pairOK t1 t21 &&
  pairOK t1 t22 &&
  pairOK t1 t23 &&
  pairOK t1 t24 &&
  pairOK t1 t25 &&
  pairOK t1 t26 &&
  pairOK t1 t27 &&
  pairOK t1 t28 &&
  pairOK t1 t29 &&
  pairOK t1 t30 &&
  pairOK t1 t31 &&
  pairOK t1 t32 &&
  pairOK t1 t33 &&
  pairOK t1 t34 &&
  pairOK t1 t35 &&
  pairOK t1 t36 &&
  pairOK t1 t37 &&
  pairOK t1 t38 &&
  pairOK t1 t39 &&
  pairOK t1 t40 &&
  pairOK t1 t41 &&
  pairOK t1 t42 &&
  pairOK t1 t43 &&
  pairOK t1 t44 &&
  pairOK t1 t45 &&
  pairOK t1 t46 &&
  pairOK t1 t47 &&
  pairOK t1 t48 &&
  pairOK t1 t49 &&
  pairOK t1 t50 &&
  pairOK t1 t51 &&
  pairOK t1 t52 &&
  pairOK t1 t53) = true
theorem q1 : Q1 := by unfold Q1; decide
def Q2 : Prop := (
  pairOK t1 t54 &&
  pairOK t1 t55 &&
  pairOK t1 t56 &&
  pairOK t1 t57 &&
  pairOK t1 t58 &&
  pairOK t1 t59 &&
  pairOK t1 t60 &&
  pairOK t1 t61 &&
  pairOK t1 t62 &&
  pairOK t1 t63 &&
  pairOK t1 t64 &&
  pairOK t1 t65 &&
  pairOK t1 t66 &&
  pairOK t1 t67 &&
  pairOK t1 t68 &&
  pairOK t1 t69 &&
  pairOK t1 t70 &&
  pairOK t1 t71 &&
  pairOK t1 t72 &&
  pairOK t1 t73 &&
  pairOK t1 t74 &&
  pairOK t1 t75 &&
  pairOK t1 t76 &&
  pairOK t2 t3 &&
  pairOK t2 t4 &&
  pairOK t2 t5 &&
  pairOK t2 t6 &&
  pairOK t2 t7 &&
  pairOK t2 t8 &&
  pairOK t2 t9 &&
  pairOK t2 t10 &&
  pairOK t2 t11 &&
  pairOK t2 t12 &&
  pairOK t2 t13 &&
  pairOK t2 t14 &&
  pairOK t2 t15 &&
  pairOK t2 t16 &&
  pairOK t2 t17 &&
  pairOK t2 t18 &&
  pairOK t2 t19 &&
  pairOK t2 t20 &&
  pairOK t2 t21 &&
  pairOK t2 t22 &&
  pairOK t2 t23 &&
  pairOK t2 t24 &&
  pairOK t2 t25 &&
  pairOK t2 t26 &&
  pairOK t2 t27 &&
  pairOK t2 t28 &&
  pairOK t2 t29 &&
  pairOK t2 t30 &&
  pairOK t2 t31 &&
  pairOK t2 t32 &&
  pairOK t2 t33 &&
  pairOK t2 t34 &&
  pairOK t2 t35 &&
  pairOK t2 t36 &&
  pairOK t2 t37 &&
  pairOK t2 t38 &&
  pairOK t2 t39 &&
  pairOK t2 t40 &&
  pairOK t2 t41 &&
  pairOK t2 t42 &&
  pairOK t2 t43) = true
theorem q2 : Q2 := by unfold Q2; decide
def Q3 : Prop := (
  pairOK t2 t44 &&
  pairOK t2 t45 &&
  pairOK t2 t46 &&
  pairOK t2 t47 &&
  pairOK t2 t48 &&
  pairOK t2 t49 &&
  pairOK t2 t50 &&
  pairOK t2 t51 &&
  pairOK t2 t52 &&
  pairOK t2 t53 &&
  pairOK t2 t54 &&
  pairOK t2 t55 &&
  pairOK t2 t56 &&
  pairOK t2 t57 &&
  pairOK t2 t58 &&
  pairOK t2 t59 &&
  pairOK t2 t60 &&
  pairOK t2 t61 &&
  pairOK t2 t62 &&
  pairOK t2 t63 &&
  pairOK t2 t64 &&
  pairOK t2 t65 &&
  pairOK t2 t66 &&
  pairOK t2 t67 &&
  pairOK t2 t68 &&
  pairOK t2 t69 &&
  pairOK t2 t70 &&
  pairOK t2 t71 &&
  pairOK t2 t72 &&
  pairOK t2 t73 &&
  pairOK t2 t74 &&
  pairOK t2 t75 &&
  pairOK t2 t76 &&
  pairOK t3 t4 &&
  pairOK t3 t5 &&
  pairOK t3 t6 &&
  pairOK t3 t7 &&
  pairOK t3 t8 &&
  pairOK t3 t9 &&
  pairOK t3 t10 &&
  pairOK t3 t11 &&
  pairOK t3 t12 &&
  pairOK t3 t13 &&
  pairOK t3 t14 &&
  pairOK t3 t15 &&
  pairOK t3 t16 &&
  pairOK t3 t17 &&
  pairOK t3 t18 &&
  pairOK t3 t19 &&
  pairOK t3 t20 &&
  pairOK t3 t21 &&
  pairOK t3 t22 &&
  pairOK t3 t23 &&
  pairOK t3 t24 &&
  pairOK t3 t25 &&
  pairOK t3 t26 &&
  pairOK t3 t27 &&
  pairOK t3 t28 &&
  pairOK t3 t29 &&
  pairOK t3 t30 &&
  pairOK t3 t31 &&
  pairOK t3 t32 &&
  pairOK t3 t33 &&
  pairOK t3 t34) = true
theorem q3 : Q3 := by unfold Q3; decide
def Q4 : Prop := (
  pairOK t3 t35 &&
  pairOK t3 t36 &&
  pairOK t3 t37 &&
  pairOK t3 t38 &&
  pairOK t3 t39 &&
  pairOK t3 t40 &&
  pairOK t3 t41 &&
  pairOK t3 t42 &&
  pairOK t3 t43 &&
  pairOK t3 t44 &&
  pairOK t3 t45 &&
  pairOK t3 t46 &&
  pairOK t3 t47 &&
  pairOK t3 t48 &&
  pairOK t3 t49 &&
  pairOK t3 t50 &&
  pairOK t3 t51 &&
  pairOK t3 t52 &&
  pairOK t3 t53 &&
  pairOK t3 t54 &&
  pairOK t3 t55 &&
  pairOK t3 t56 &&
  pairOK t3 t57 &&
  pairOK t3 t58 &&
  pairOK t3 t59 &&
  pairOK t3 t60 &&
  pairOK t3 t61 &&
  pairOK t3 t62 &&
  pairOK t3 t63 &&
  pairOK t3 t64 &&
  pairOK t3 t65 &&
  pairOK t3 t66 &&
  pairOK t3 t67 &&
  pairOK t3 t68 &&
  pairOK t3 t69 &&
  pairOK t3 t70 &&
  pairOK t3 t71 &&
  pairOK t3 t72 &&
  pairOK t3 t73 &&
  pairOK t3 t74 &&
  pairOK t3 t75 &&
  pairOK t3 t76 &&
  pairOK t4 t5 &&
  pairOK t4 t6 &&
  pairOK t4 t7 &&
  pairOK t4 t8 &&
  pairOK t4 t9 &&
  pairOK t4 t10 &&
  pairOK t4 t11 &&
  pairOK t4 t12 &&
  pairOK t4 t13 &&
  pairOK t4 t14 &&
  pairOK t4 t15 &&
  pairOK t4 t16 &&
  pairOK t4 t17 &&
  pairOK t4 t18 &&
  pairOK t4 t19 &&
  pairOK t4 t20 &&
  pairOK t4 t21 &&
  pairOK t4 t22 &&
  pairOK t4 t23 &&
  pairOK t4 t24 &&
  pairOK t4 t25 &&
  pairOK t4 t26) = true
theorem q4 : Q4 := by unfold Q4; decide
def Q5 : Prop := (
  pairOK t4 t27 &&
  pairOK t4 t28 &&
  pairOK t4 t29 &&
  pairOK t4 t30 &&
  pairOK t4 t31 &&
  pairOK t4 t32 &&
  pairOK t4 t33 &&
  pairOK t4 t34 &&
  pairOK t4 t35 &&
  pairOK t4 t36 &&
  pairOK t4 t37 &&
  pairOK t4 t38 &&
  pairOK t4 t39 &&
  pairOK t4 t40 &&
  pairOK t4 t41 &&
  pairOK t4 t42 &&
  pairOK t4 t43 &&
  pairOK t4 t44 &&
  pairOK t4 t45 &&
  pairOK t4 t46 &&
  pairOK t4 t47 &&
  pairOK t4 t48 &&
  pairOK t4 t49 &&
  pairOK t4 t50 &&
  pairOK t4 t51 &&
  pairOK t4 t52 &&
  pairOK t4 t53 &&
  pairOK t4 t54 &&
  pairOK t4 t55 &&
  pairOK t4 t56 &&
  pairOK t4 t57 &&
  pairOK t4 t58 &&
  pairOK t4 t59 &&
  pairOK t4 t60 &&
  pairOK t4 t61 &&
  pairOK t4 t62 &&
  pairOK t4 t63 &&
  pairOK t4 t64 &&
  pairOK t4 t65 &&
  pairOK t4 t66 &&
  pairOK t4 t67 &&
  pairOK t4 t68 &&
  pairOK t4 t69 &&
  pairOK t4 t70 &&
  pairOK t4 t71 &&
  pairOK t4 t72 &&
  pairOK t4 t73 &&
  pairOK t4 t74 &&
  pairOK t4 t75 &&
  pairOK t4 t76 &&
  pairOK t5 t6 &&
  pairOK t5 t7 &&
  pairOK t5 t8 &&
  pairOK t5 t9 &&
  pairOK t5 t10 &&
  pairOK t5 t11 &&
  pairOK t5 t12 &&
  pairOK t5 t13 &&
  pairOK t5 t14 &&
  pairOK t5 t15 &&
  pairOK t5 t16 &&
  pairOK t5 t17 &&
  pairOK t5 t18 &&
  pairOK t5 t19) = true
theorem q5 : Q5 := by unfold Q5; decide
def Q6 : Prop := (
  pairOK t5 t20 &&
  pairOK t5 t21 &&
  pairOK t5 t22 &&
  pairOK t5 t23 &&
  pairOK t5 t24 &&
  pairOK t5 t25 &&
  pairOK t5 t26 &&
  pairOK t5 t27 &&
  pairOK t5 t28 &&
  pairOK t5 t29 &&
  pairOK t5 t30 &&
  pairOK t5 t31 &&
  pairOK t5 t32 &&
  pairOK t5 t33 &&
  pairOK t5 t34 &&
  pairOK t5 t35 &&
  pairOK t5 t36 &&
  pairOK t5 t37 &&
  pairOK t5 t38 &&
  pairOK t5 t39 &&
  pairOK t5 t40 &&
  pairOK t5 t41 &&
  pairOK t5 t42 &&
  pairOK t5 t43 &&
  pairOK t5 t44 &&
  pairOK t5 t45 &&
  pairOK t5 t46 &&
  pairOK t5 t47 &&
  pairOK t5 t48 &&
  pairOK t5 t49 &&
  pairOK t5 t50 &&
  pairOK t5 t51 &&
  pairOK t5 t52 &&
  pairOK t5 t53 &&
  pairOK t5 t54 &&
  pairOK t5 t55 &&
  pairOK t5 t56 &&
  pairOK t5 t57 &&
  pairOK t5 t58 &&
  pairOK t5 t59 &&
  pairOK t5 t60 &&
  pairOK t5 t61 &&
  pairOK t5 t62 &&
  pairOK t5 t63 &&
  pairOK t5 t64 &&
  pairOK t5 t65 &&
  pairOK t5 t66 &&
  pairOK t5 t67 &&
  pairOK t5 t68 &&
  pairOK t5 t69 &&
  pairOK t5 t70 &&
  pairOK t5 t71 &&
  pairOK t5 t72 &&
  pairOK t5 t73 &&
  pairOK t5 t74 &&
  pairOK t5 t75 &&
  pairOK t5 t76 &&
  pairOK t6 t7 &&
  pairOK t6 t8 &&
  pairOK t6 t9 &&
  pairOK t6 t10 &&
  pairOK t6 t11 &&
  pairOK t6 t12 &&
  pairOK t6 t13) = true
theorem q6 : Q6 := by unfold Q6; decide
def Q7 : Prop := (
  pairOK t6 t14 &&
  pairOK t6 t15 &&
  pairOK t6 t16 &&
  pairOK t6 t17 &&
  pairOK t6 t18 &&
  pairOK t6 t19 &&
  pairOK t6 t20 &&
  pairOK t6 t21 &&
  pairOK t6 t22 &&
  pairOK t6 t23 &&
  pairOK t6 t24 &&
  pairOK t6 t25 &&
  pairOK t6 t26 &&
  pairOK t6 t27 &&
  pairOK t6 t28 &&
  pairOK t6 t29 &&
  pairOK t6 t30 &&
  pairOK t6 t31 &&
  pairOK t6 t32 &&
  pairOK t6 t33 &&
  pairOK t6 t34 &&
  pairOK t6 t35 &&
  pairOK t6 t36 &&
  pairOK t6 t37 &&
  pairOK t6 t38 &&
  pairOK t6 t39 &&
  pairOK t6 t40 &&
  pairOK t6 t41 &&
  pairOK t6 t42 &&
  pairOK t6 t43 &&
  pairOK t6 t44 &&
  pairOK t6 t45 &&
  pairOK t6 t46 &&
  pairOK t6 t47 &&
  pairOK t6 t48 &&
  pairOK t6 t49 &&
  pairOK t6 t50 &&
  pairOK t6 t51 &&
  pairOK t6 t52 &&
  pairOK t6 t53 &&
  pairOK t6 t54 &&
  pairOK t6 t55 &&
  pairOK t6 t56 &&
  pairOK t6 t57 &&
  pairOK t6 t58 &&
  pairOK t6 t59 &&
  pairOK t6 t60 &&
  pairOK t6 t61 &&
  pairOK t6 t62 &&
  pairOK t6 t63 &&
  pairOK t6 t64 &&
  pairOK t6 t65 &&
  pairOK t6 t66 &&
  pairOK t6 t67 &&
  pairOK t6 t68 &&
  pairOK t6 t69 &&
  pairOK t6 t70 &&
  pairOK t6 t71 &&
  pairOK t6 t72 &&
  pairOK t6 t73 &&
  pairOK t6 t74 &&
  pairOK t6 t75 &&
  pairOK t6 t76 &&
  pairOK t7 t8) = true
theorem q7 : Q7 := by unfold Q7; decide
def Q8 : Prop := (
  pairOK t7 t9 &&
  pairOK t7 t10 &&
  pairOK t7 t11 &&
  pairOK t7 t12 &&
  pairOK t7 t13 &&
  pairOK t7 t14 &&
  pairOK t7 t15 &&
  pairOK t7 t16 &&
  pairOK t7 t17 &&
  pairOK t7 t18 &&
  pairOK t7 t19 &&
  pairOK t7 t20 &&
  pairOK t7 t21 &&
  pairOK t7 t22 &&
  pairOK t7 t23 &&
  pairOK t7 t24 &&
  pairOK t7 t25 &&
  pairOK t7 t26 &&
  pairOK t7 t27 &&
  pairOK t7 t28 &&
  pairOK t7 t29 &&
  pairOK t7 t30 &&
  pairOK t7 t31 &&
  pairOK t7 t32 &&
  pairOK t7 t33 &&
  pairOK t7 t34 &&
  pairOK t7 t35 &&
  pairOK t7 t36 &&
  pairOK t7 t37 &&
  pairOK t7 t38 &&
  pairOK t7 t39 &&
  pairOK t7 t40 &&
  pairOK t7 t41 &&
  pairOK t7 t42 &&
  pairOK t7 t43 &&
  pairOK t7 t44 &&
  pairOK t7 t45 &&
  pairOK t7 t46 &&
  pairOK t7 t47 &&
  pairOK t7 t48 &&
  pairOK t7 t49 &&
  pairOK t7 t50 &&
  pairOK t7 t51 &&
  pairOK t7 t52 &&
  pairOK t7 t53 &&
  pairOK t7 t54 &&
  pairOK t7 t55 &&
  pairOK t7 t56 &&
  pairOK t7 t57 &&
  pairOK t7 t58 &&
  pairOK t7 t59 &&
  pairOK t7 t60 &&
  pairOK t7 t61 &&
  pairOK t7 t62 &&
  pairOK t7 t63 &&
  pairOK t7 t64 &&
  pairOK t7 t65 &&
  pairOK t7 t66 &&
  pairOK t7 t67 &&
  pairOK t7 t68 &&
  pairOK t7 t69 &&
  pairOK t7 t70 &&
  pairOK t7 t71 &&
  pairOK t7 t72) = true
theorem q8 : Q8 := by unfold Q8; decide
def Q9 : Prop := (
  pairOK t7 t73 &&
  pairOK t7 t74 &&
  pairOK t7 t75 &&
  pairOK t7 t76 &&
  pairOK t8 t9 &&
  pairOK t8 t10 &&
  pairOK t8 t11 &&
  pairOK t8 t12 &&
  pairOK t8 t13 &&
  pairOK t8 t14 &&
  pairOK t8 t15 &&
  pairOK t8 t16 &&
  pairOK t8 t17 &&
  pairOK t8 t18 &&
  pairOK t8 t19 &&
  pairOK t8 t20 &&
  pairOK t8 t21 &&
  pairOK t8 t22 &&
  pairOK t8 t23 &&
  pairOK t8 t24 &&
  pairOK t8 t25 &&
  pairOK t8 t26 &&
  pairOK t8 t27 &&
  pairOK t8 t28 &&
  pairOK t8 t29 &&
  pairOK t8 t30 &&
  pairOK t8 t31 &&
  pairOK t8 t32 &&
  pairOK t8 t33 &&
  pairOK t8 t34 &&
  pairOK t8 t35 &&
  pairOK t8 t36 &&
  pairOK t8 t37 &&
  pairOK t8 t38 &&
  pairOK t8 t39 &&
  pairOK t8 t40 &&
  pairOK t8 t41 &&
  pairOK t8 t42 &&
  pairOK t8 t43 &&
  pairOK t8 t44 &&
  pairOK t8 t45 &&
  pairOK t8 t46 &&
  pairOK t8 t47 &&
  pairOK t8 t48 &&
  pairOK t8 t49 &&
  pairOK t8 t50 &&
  pairOK t8 t51 &&
  pairOK t8 t52 &&
  pairOK t8 t53 &&
  pairOK t8 t54 &&
  pairOK t8 t55 &&
  pairOK t8 t56 &&
  pairOK t8 t57 &&
  pairOK t8 t58 &&
  pairOK t8 t59 &&
  pairOK t8 t60 &&
  pairOK t8 t61 &&
  pairOK t8 t62 &&
  pairOK t8 t63 &&
  pairOK t8 t64 &&
  pairOK t8 t65 &&
  pairOK t8 t66 &&
  pairOK t8 t67 &&
  pairOK t8 t68) = true
theorem q9 : Q9 := by unfold Q9; decide
def Q10 : Prop := (
  pairOK t8 t69 &&
  pairOK t8 t70 &&
  pairOK t8 t71 &&
  pairOK t8 t72 &&
  pairOK t8 t73 &&
  pairOK t8 t74 &&
  pairOK t8 t75 &&
  pairOK t8 t76 &&
  pairOK t9 t10 &&
  pairOK t9 t11 &&
  pairOK t9 t12 &&
  pairOK t9 t13 &&
  pairOK t9 t14 &&
  pairOK t9 t15 &&
  pairOK t9 t16 &&
  pairOK t9 t17 &&
  pairOK t9 t18 &&
  pairOK t9 t19 &&
  pairOK t9 t20 &&
  pairOK t9 t21 &&
  pairOK t9 t22 &&
  pairOK t9 t23 &&
  pairOK t9 t24 &&
  pairOK t9 t25 &&
  pairOK t9 t26 &&
  pairOK t9 t27 &&
  pairOK t9 t28 &&
  pairOK t9 t29 &&
  pairOK t9 t30 &&
  pairOK t9 t31 &&
  pairOK t9 t32 &&
  pairOK t9 t33 &&
  pairOK t9 t34 &&
  pairOK t9 t35 &&
  pairOK t9 t36 &&
  pairOK t9 t37 &&
  pairOK t9 t38 &&
  pairOK t9 t39 &&
  pairOK t9 t40 &&
  pairOK t9 t41 &&
  pairOK t9 t42 &&
  pairOK t9 t43 &&
  pairOK t9 t44 &&
  pairOK t9 t45 &&
  pairOK t9 t46 &&
  pairOK t9 t47 &&
  pairOK t9 t48 &&
  pairOK t9 t49 &&
  pairOK t9 t50 &&
  pairOK t9 t51 &&
  pairOK t9 t52 &&
  pairOK t9 t53 &&
  pairOK t9 t54 &&
  pairOK t9 t55 &&
  pairOK t9 t56 &&
  pairOK t9 t57 &&
  pairOK t9 t58 &&
  pairOK t9 t59 &&
  pairOK t9 t60 &&
  pairOK t9 t61 &&
  pairOK t9 t62 &&
  pairOK t9 t63 &&
  pairOK t9 t64 &&
  pairOK t9 t65) = true
theorem q10 : Q10 := by unfold Q10; decide
def Q11 : Prop := (
  pairOK t9 t66 &&
  pairOK t9 t67 &&
  pairOK t9 t68 &&
  pairOK t9 t69 &&
  pairOK t9 t70 &&
  pairOK t9 t71 &&
  pairOK t9 t72 &&
  pairOK t9 t73 &&
  pairOK t9 t74 &&
  pairOK t9 t75 &&
  pairOK t9 t76 &&
  pairOK t10 t11 &&
  pairOK t10 t12 &&
  pairOK t10 t13 &&
  pairOK t10 t14 &&
  pairOK t10 t15 &&
  pairOK t10 t16 &&
  pairOK t10 t17 &&
  pairOK t10 t18 &&
  pairOK t10 t19 &&
  pairOK t10 t20 &&
  pairOK t10 t21 &&
  pairOK t10 t22 &&
  pairOK t10 t23 &&
  pairOK t10 t24 &&
  pairOK t10 t25 &&
  pairOK t10 t26 &&
  pairOK t10 t27 &&
  pairOK t10 t28 &&
  pairOK t10 t29 &&
  pairOK t10 t30 &&
  pairOK t10 t31 &&
  pairOK t10 t32 &&
  pairOK t10 t33 &&
  pairOK t10 t34 &&
  pairOK t10 t35 &&
  pairOK t10 t36 &&
  pairOK t10 t37 &&
  pairOK t10 t38 &&
  pairOK t10 t39 &&
  pairOK t10 t40 &&
  pairOK t10 t41 &&
  pairOK t10 t42 &&
  pairOK t10 t43 &&
  pairOK t10 t44 &&
  pairOK t10 t45 &&
  pairOK t10 t46 &&
  pairOK t10 t47 &&
  pairOK t10 t48 &&
  pairOK t10 t49 &&
  pairOK t10 t50 &&
  pairOK t10 t51 &&
  pairOK t10 t52 &&
  pairOK t10 t53 &&
  pairOK t10 t54 &&
  pairOK t10 t55 &&
  pairOK t10 t56 &&
  pairOK t10 t57 &&
  pairOK t10 t58 &&
  pairOK t10 t59 &&
  pairOK t10 t60 &&
  pairOK t10 t61 &&
  pairOK t10 t62 &&
  pairOK t10 t63) = true
theorem q11 : Q11 := by unfold Q11; decide
def Q12 : Prop := (
  pairOK t10 t64 &&
  pairOK t10 t65 &&
  pairOK t10 t66 &&
  pairOK t10 t67 &&
  pairOK t10 t68 &&
  pairOK t10 t69 &&
  pairOK t10 t70 &&
  pairOK t10 t71 &&
  pairOK t10 t72 &&
  pairOK t10 t73 &&
  pairOK t10 t74 &&
  pairOK t10 t75 &&
  pairOK t10 t76 &&
  pairOK t11 t12 &&
  pairOK t11 t13 &&
  pairOK t11 t14 &&
  pairOK t11 t15 &&
  pairOK t11 t16 &&
  pairOK t11 t17 &&
  pairOK t11 t18 &&
  pairOK t11 t19 &&
  pairOK t11 t20 &&
  pairOK t11 t21 &&
  pairOK t11 t22 &&
  pairOK t11 t23 &&
  pairOK t11 t24 &&
  pairOK t11 t25 &&
  pairOK t11 t26 &&
  pairOK t11 t27 &&
  pairOK t11 t28 &&
  pairOK t11 t29 &&
  pairOK t11 t30 &&
  pairOK t11 t31 &&
  pairOK t11 t32 &&
  pairOK t11 t33 &&
  pairOK t11 t34 &&
  pairOK t11 t35 &&
  pairOK t11 t36 &&
  pairOK t11 t37 &&
  pairOK t11 t38 &&
  pairOK t11 t39 &&
  pairOK t11 t40 &&
  pairOK t11 t41 &&
  pairOK t11 t42 &&
  pairOK t11 t43 &&
  pairOK t11 t44 &&
  pairOK t11 t45 &&
  pairOK t11 t46 &&
  pairOK t11 t47 &&
  pairOK t11 t48 &&
  pairOK t11 t49 &&
  pairOK t11 t50 &&
  pairOK t11 t51 &&
  pairOK t11 t52 &&
  pairOK t11 t53 &&
  pairOK t11 t54 &&
  pairOK t11 t55 &&
  pairOK t11 t56 &&
  pairOK t11 t57 &&
  pairOK t11 t58 &&
  pairOK t11 t59 &&
  pairOK t11 t60 &&
  pairOK t11 t61 &&
  pairOK t11 t62) = true
theorem q12 : Q12 := by unfold Q12; decide
def Q13 : Prop := (
  pairOK t11 t63 &&
  pairOK t11 t64 &&
  pairOK t11 t65 &&
  pairOK t11 t66 &&
  pairOK t11 t67 &&
  pairOK t11 t68 &&
  pairOK t11 t69 &&
  pairOK t11 t70 &&
  pairOK t11 t71 &&
  pairOK t11 t72 &&
  pairOK t11 t73 &&
  pairOK t11 t74 &&
  pairOK t11 t75 &&
  pairOK t11 t76 &&
  pairOK t12 t13 &&
  pairOK t12 t14 &&
  pairOK t12 t15 &&
  pairOK t12 t16 &&
  pairOK t12 t17 &&
  pairOK t12 t18 &&
  pairOK t12 t19 &&
  pairOK t12 t20 &&
  pairOK t12 t21 &&
  pairOK t12 t22 &&
  pairOK t12 t23 &&
  pairOK t12 t24 &&
  pairOK t12 t25 &&
  pairOK t12 t26 &&
  pairOK t12 t27 &&
  pairOK t12 t28 &&
  pairOK t12 t29 &&
  pairOK t12 t30 &&
  pairOK t12 t31 &&
  pairOK t12 t32 &&
  pairOK t12 t33 &&
  pairOK t12 t34 &&
  pairOK t12 t35 &&
  pairOK t12 t36 &&
  pairOK t12 t37 &&
  pairOK t12 t38 &&
  pairOK t12 t39 &&
  pairOK t12 t40 &&
  pairOK t12 t41 &&
  pairOK t12 t42 &&
  pairOK t12 t43 &&
  pairOK t12 t44 &&
  pairOK t12 t45 &&
  pairOK t12 t46 &&
  pairOK t12 t47 &&
  pairOK t12 t48 &&
  pairOK t12 t49 &&
  pairOK t12 t50 &&
  pairOK t12 t51 &&
  pairOK t12 t52 &&
  pairOK t12 t53 &&
  pairOK t12 t54 &&
  pairOK t12 t55 &&
  pairOK t12 t56 &&
  pairOK t12 t57 &&
  pairOK t12 t58 &&
  pairOK t12 t59 &&
  pairOK t12 t60 &&
  pairOK t12 t61 &&
  pairOK t12 t62) = true
theorem q13 : Q13 := by unfold Q13; decide
def Q14 : Prop := (
  pairOK t12 t63 &&
  pairOK t12 t64 &&
  pairOK t12 t65 &&
  pairOK t12 t66 &&
  pairOK t12 t67 &&
  pairOK t12 t68 &&
  pairOK t12 t69 &&
  pairOK t12 t70 &&
  pairOK t12 t71 &&
  pairOK t12 t72 &&
  pairOK t12 t73 &&
  pairOK t12 t74 &&
  pairOK t12 t75 &&
  pairOK t12 t76 &&
  pairOK t13 t14 &&
  pairOK t13 t15 &&
  pairOK t13 t16 &&
  pairOK t13 t17 &&
  pairOK t13 t18 &&
  pairOK t13 t19 &&
  pairOK t13 t20 &&
  pairOK t13 t21 &&
  pairOK t13 t22 &&
  pairOK t13 t23 &&
  pairOK t13 t24 &&
  pairOK t13 t25 &&
  pairOK t13 t26 &&
  pairOK t13 t27 &&
  pairOK t13 t28 &&
  pairOK t13 t29 &&
  pairOK t13 t30 &&
  pairOK t13 t31 &&
  pairOK t13 t32 &&
  pairOK t13 t33 &&
  pairOK t13 t34 &&
  pairOK t13 t35 &&
  pairOK t13 t36 &&
  pairOK t13 t37 &&
  pairOK t13 t38 &&
  pairOK t13 t39 &&
  pairOK t13 t40 &&
  pairOK t13 t41 &&
  pairOK t13 t42 &&
  pairOK t13 t43 &&
  pairOK t13 t44 &&
  pairOK t13 t45 &&
  pairOK t13 t46 &&
  pairOK t13 t47 &&
  pairOK t13 t48 &&
  pairOK t13 t49 &&
  pairOK t13 t50 &&
  pairOK t13 t51 &&
  pairOK t13 t52 &&
  pairOK t13 t53 &&
  pairOK t13 t54 &&
  pairOK t13 t55 &&
  pairOK t13 t56 &&
  pairOK t13 t57 &&
  pairOK t13 t58 &&
  pairOK t13 t59 &&
  pairOK t13 t60 &&
  pairOK t13 t61 &&
  pairOK t13 t62 &&
  pairOK t13 t63) = true
theorem q14 : Q14 := by unfold Q14; decide
def Q15 : Prop := (
  pairOK t13 t64 &&
  pairOK t13 t65 &&
  pairOK t13 t66 &&
  pairOK t13 t67 &&
  pairOK t13 t68 &&
  pairOK t13 t69 &&
  pairOK t13 t70 &&
  pairOK t13 t71 &&
  pairOK t13 t72 &&
  pairOK t13 t73 &&
  pairOK t13 t74 &&
  pairOK t13 t75 &&
  pairOK t13 t76 &&
  pairOK t14 t15 &&
  pairOK t14 t16 &&
  pairOK t14 t17 &&
  pairOK t14 t18 &&
  pairOK t14 t19 &&
  pairOK t14 t20 &&
  pairOK t14 t21 &&
  pairOK t14 t22 &&
  pairOK t14 t23 &&
  pairOK t14 t24 &&
  pairOK t14 t25 &&
  pairOK t14 t26 &&
  pairOK t14 t27 &&
  pairOK t14 t28 &&
  pairOK t14 t29 &&
  pairOK t14 t30 &&
  pairOK t14 t31 &&
  pairOK t14 t32 &&
  pairOK t14 t33 &&
  pairOK t14 t34 &&
  pairOK t14 t35 &&
  pairOK t14 t36 &&
  pairOK t14 t37 &&
  pairOK t14 t38 &&
  pairOK t14 t39 &&
  pairOK t14 t40 &&
  pairOK t14 t41 &&
  pairOK t14 t42 &&
  pairOK t14 t43 &&
  pairOK t14 t44 &&
  pairOK t14 t45 &&
  pairOK t14 t46 &&
  pairOK t14 t47 &&
  pairOK t14 t48 &&
  pairOK t14 t49 &&
  pairOK t14 t50 &&
  pairOK t14 t51 &&
  pairOK t14 t52 &&
  pairOK t14 t53 &&
  pairOK t14 t54 &&
  pairOK t14 t55 &&
  pairOK t14 t56 &&
  pairOK t14 t57 &&
  pairOK t14 t58 &&
  pairOK t14 t59 &&
  pairOK t14 t60 &&
  pairOK t14 t61 &&
  pairOK t14 t62 &&
  pairOK t14 t63 &&
  pairOK t14 t64 &&
  pairOK t14 t65) = true
theorem q15 : Q15 := by unfold Q15; decide
def Q16 : Prop := (
  pairOK t14 t66 &&
  pairOK t14 t67 &&
  pairOK t14 t68 &&
  pairOK t14 t69 &&
  pairOK t14 t70 &&
  pairOK t14 t71 &&
  pairOK t14 t72 &&
  pairOK t14 t73 &&
  pairOK t14 t74 &&
  pairOK t14 t75 &&
  pairOK t14 t76 &&
  pairOK t15 t16 &&
  pairOK t15 t17 &&
  pairOK t15 t18 &&
  pairOK t15 t19 &&
  pairOK t15 t20 &&
  pairOK t15 t21 &&
  pairOK t15 t22 &&
  pairOK t15 t23 &&
  pairOK t15 t24 &&
  pairOK t15 t25 &&
  pairOK t15 t26 &&
  pairOK t15 t27 &&
  pairOK t15 t28 &&
  pairOK t15 t29 &&
  pairOK t15 t30 &&
  pairOK t15 t31 &&
  pairOK t15 t32 &&
  pairOK t15 t33 &&
  pairOK t15 t34 &&
  pairOK t15 t35 &&
  pairOK t15 t36 &&
  pairOK t15 t37 &&
  pairOK t15 t38 &&
  pairOK t15 t39 &&
  pairOK t15 t40 &&
  pairOK t15 t41 &&
  pairOK t15 t42 &&
  pairOK t15 t43 &&
  pairOK t15 t44 &&
  pairOK t15 t45 &&
  pairOK t15 t46 &&
  pairOK t15 t47 &&
  pairOK t15 t48 &&
  pairOK t15 t49 &&
  pairOK t15 t50 &&
  pairOK t15 t51 &&
  pairOK t15 t52 &&
  pairOK t15 t53 &&
  pairOK t15 t54 &&
  pairOK t15 t55 &&
  pairOK t15 t56 &&
  pairOK t15 t57 &&
  pairOK t15 t58 &&
  pairOK t15 t59 &&
  pairOK t15 t60 &&
  pairOK t15 t61 &&
  pairOK t15 t62 &&
  pairOK t15 t63 &&
  pairOK t15 t64 &&
  pairOK t15 t65 &&
  pairOK t15 t66 &&
  pairOK t15 t67 &&
  pairOK t15 t68) = true
theorem q16 : Q16 := by unfold Q16; decide
def Q17 : Prop := (
  pairOK t15 t69 &&
  pairOK t15 t70 &&
  pairOK t15 t71 &&
  pairOK t15 t72 &&
  pairOK t15 t73 &&
  pairOK t15 t74 &&
  pairOK t15 t75 &&
  pairOK t15 t76 &&
  pairOK t16 t17 &&
  pairOK t16 t18 &&
  pairOK t16 t19 &&
  pairOK t16 t20 &&
  pairOK t16 t21 &&
  pairOK t16 t22 &&
  pairOK t16 t23 &&
  pairOK t16 t24 &&
  pairOK t16 t25 &&
  pairOK t16 t26 &&
  pairOK t16 t27 &&
  pairOK t16 t28 &&
  pairOK t16 t29 &&
  pairOK t16 t30 &&
  pairOK t16 t31 &&
  pairOK t16 t32 &&
  pairOK t16 t33 &&
  pairOK t16 t34 &&
  pairOK t16 t35 &&
  pairOK t16 t36 &&
  pairOK t16 t37 &&
  pairOK t16 t38 &&
  pairOK t16 t39 &&
  pairOK t16 t40 &&
  pairOK t16 t41 &&
  pairOK t16 t42 &&
  pairOK t16 t43 &&
  pairOK t16 t44 &&
  pairOK t16 t45 &&
  pairOK t16 t46 &&
  pairOK t16 t47 &&
  pairOK t16 t48 &&
  pairOK t16 t49 &&
  pairOK t16 t50 &&
  pairOK t16 t51 &&
  pairOK t16 t52 &&
  pairOK t16 t53 &&
  pairOK t16 t54 &&
  pairOK t16 t55 &&
  pairOK t16 t56 &&
  pairOK t16 t57 &&
  pairOK t16 t58 &&
  pairOK t16 t59 &&
  pairOK t16 t60 &&
  pairOK t16 t61 &&
  pairOK t16 t62 &&
  pairOK t16 t63 &&
  pairOK t16 t64 &&
  pairOK t16 t65 &&
  pairOK t16 t66 &&
  pairOK t16 t67 &&
  pairOK t16 t68 &&
  pairOK t16 t69 &&
  pairOK t16 t70 &&
  pairOK t16 t71 &&
  pairOK t16 t72) = true
theorem q17 : Q17 := by unfold Q17; decide
def Q18 : Prop := (
  pairOK t16 t73 &&
  pairOK t16 t74 &&
  pairOK t16 t75 &&
  pairOK t16 t76 &&
  pairOK t17 t18 &&
  pairOK t17 t19 &&
  pairOK t17 t20 &&
  pairOK t17 t21 &&
  pairOK t17 t22 &&
  pairOK t17 t23 &&
  pairOK t17 t24 &&
  pairOK t17 t25 &&
  pairOK t17 t26 &&
  pairOK t17 t27 &&
  pairOK t17 t28 &&
  pairOK t17 t29 &&
  pairOK t17 t30 &&
  pairOK t17 t31 &&
  pairOK t17 t32 &&
  pairOK t17 t33 &&
  pairOK t17 t34 &&
  pairOK t17 t35 &&
  pairOK t17 t36 &&
  pairOK t17 t37 &&
  pairOK t17 t38 &&
  pairOK t17 t39 &&
  pairOK t17 t40 &&
  pairOK t17 t41 &&
  pairOK t17 t42 &&
  pairOK t17 t43 &&
  pairOK t17 t44 &&
  pairOK t17 t45 &&
  pairOK t17 t46 &&
  pairOK t17 t47 &&
  pairOK t17 t48 &&
  pairOK t17 t49 &&
  pairOK t17 t50 &&
  pairOK t17 t51 &&
  pairOK t17 t52 &&
  pairOK t17 t53 &&
  pairOK t17 t54 &&
  pairOK t17 t55 &&
  pairOK t17 t56 &&
  pairOK t17 t57 &&
  pairOK t17 t58 &&
  pairOK t17 t59 &&
  pairOK t17 t60 &&
  pairOK t17 t61 &&
  pairOK t17 t62 &&
  pairOK t17 t63 &&
  pairOK t17 t64 &&
  pairOK t17 t65 &&
  pairOK t17 t66 &&
  pairOK t17 t67 &&
  pairOK t17 t68 &&
  pairOK t17 t69 &&
  pairOK t17 t70 &&
  pairOK t17 t71 &&
  pairOK t17 t72 &&
  pairOK t17 t73 &&
  pairOK t17 t74 &&
  pairOK t17 t75 &&
  pairOK t17 t76 &&
  pairOK t18 t19) = true
theorem q18 : Q18 := by unfold Q18; decide
def Q19 : Prop := (
  pairOK t18 t20 &&
  pairOK t18 t21 &&
  pairOK t18 t22 &&
  pairOK t18 t23 &&
  pairOK t18 t24 &&
  pairOK t18 t25 &&
  pairOK t18 t26 &&
  pairOK t18 t27 &&
  pairOK t18 t28 &&
  pairOK t18 t29 &&
  pairOK t18 t30 &&
  pairOK t18 t31 &&
  pairOK t18 t32 &&
  pairOK t18 t33 &&
  pairOK t18 t34 &&
  pairOK t18 t35 &&
  pairOK t18 t36 &&
  pairOK t18 t37 &&
  pairOK t18 t38 &&
  pairOK t18 t39 &&
  pairOK t18 t40 &&
  pairOK t18 t41 &&
  pairOK t18 t42 &&
  pairOK t18 t43 &&
  pairOK t18 t44 &&
  pairOK t18 t45 &&
  pairOK t18 t46 &&
  pairOK t18 t47 &&
  pairOK t18 t48 &&
  pairOK t18 t49 &&
  pairOK t18 t50 &&
  pairOK t18 t51 &&
  pairOK t18 t52 &&
  pairOK t18 t53 &&
  pairOK t18 t54 &&
  pairOK t18 t55 &&
  pairOK t18 t56 &&
  pairOK t18 t57 &&
  pairOK t18 t58 &&
  pairOK t18 t59 &&
  pairOK t18 t60 &&
  pairOK t18 t61 &&
  pairOK t18 t62 &&
  pairOK t18 t63 &&
  pairOK t18 t64 &&
  pairOK t18 t65 &&
  pairOK t18 t66 &&
  pairOK t18 t67 &&
  pairOK t18 t68 &&
  pairOK t18 t69 &&
  pairOK t18 t70 &&
  pairOK t18 t71 &&
  pairOK t18 t72 &&
  pairOK t18 t73 &&
  pairOK t18 t74 &&
  pairOK t18 t75 &&
  pairOK t18 t76 &&
  pairOK t19 t20 &&
  pairOK t19 t21 &&
  pairOK t19 t22 &&
  pairOK t19 t23 &&
  pairOK t19 t24 &&
  pairOK t19 t25 &&
  pairOK t19 t26) = true
theorem q19 : Q19 := by unfold Q19; decide
def Q20 : Prop := (
  pairOK t19 t27 &&
  pairOK t19 t28 &&
  pairOK t19 t29 &&
  pairOK t19 t30 &&
  pairOK t19 t31 &&
  pairOK t19 t32 &&
  pairOK t19 t33 &&
  pairOK t19 t34 &&
  pairOK t19 t35 &&
  pairOK t19 t36 &&
  pairOK t19 t37 &&
  pairOK t19 t38 &&
  pairOK t19 t39 &&
  pairOK t19 t40 &&
  pairOK t19 t41 &&
  pairOK t19 t42 &&
  pairOK t19 t43 &&
  pairOK t19 t44 &&
  pairOK t19 t45 &&
  pairOK t19 t46 &&
  pairOK t19 t47 &&
  pairOK t19 t48 &&
  pairOK t19 t49 &&
  pairOK t19 t50 &&
  pairOK t19 t51 &&
  pairOK t19 t52 &&
  pairOK t19 t53 &&
  pairOK t19 t54 &&
  pairOK t19 t55 &&
  pairOK t19 t56 &&
  pairOK t19 t57 &&
  pairOK t19 t58 &&
  pairOK t19 t59 &&
  pairOK t19 t60 &&
  pairOK t19 t61 &&
  pairOK t19 t62 &&
  pairOK t19 t63 &&
  pairOK t19 t64 &&
  pairOK t19 t65 &&
  pairOK t19 t66 &&
  pairOK t19 t67 &&
  pairOK t19 t68 &&
  pairOK t19 t69 &&
  pairOK t19 t70 &&
  pairOK t19 t71 &&
  pairOK t19 t72 &&
  pairOK t19 t73 &&
  pairOK t19 t74 &&
  pairOK t19 t75 &&
  pairOK t19 t76 &&
  pairOK t20 t21 &&
  pairOK t20 t22 &&
  pairOK t20 t23 &&
  pairOK t20 t24 &&
  pairOK t20 t25 &&
  pairOK t20 t26 &&
  pairOK t20 t27 &&
  pairOK t20 t28 &&
  pairOK t20 t29 &&
  pairOK t20 t30 &&
  pairOK t20 t31 &&
  pairOK t20 t32 &&
  pairOK t20 t33 &&
  pairOK t20 t34) = true
theorem q20 : Q20 := by unfold Q20; decide
def Q21 : Prop := (
  pairOK t20 t35 &&
  pairOK t20 t36 &&
  pairOK t20 t37 &&
  pairOK t20 t38 &&
  pairOK t20 t39 &&
  pairOK t20 t40 &&
  pairOK t20 t41 &&
  pairOK t20 t42 &&
  pairOK t20 t43 &&
  pairOK t20 t44 &&
  pairOK t20 t45 &&
  pairOK t20 t46 &&
  pairOK t20 t47 &&
  pairOK t20 t48 &&
  pairOK t20 t49 &&
  pairOK t20 t50 &&
  pairOK t20 t51 &&
  pairOK t20 t52 &&
  pairOK t20 t53 &&
  pairOK t20 t54 &&
  pairOK t20 t55 &&
  pairOK t20 t56 &&
  pairOK t20 t57 &&
  pairOK t20 t58 &&
  pairOK t20 t59 &&
  pairOK t20 t60 &&
  pairOK t20 t61 &&
  pairOK t20 t62 &&
  pairOK t20 t63 &&
  pairOK t20 t64 &&
  pairOK t20 t65 &&
  pairOK t20 t66 &&
  pairOK t20 t67 &&
  pairOK t20 t68 &&
  pairOK t20 t69 &&
  pairOK t20 t70 &&
  pairOK t20 t71 &&
  pairOK t20 t72 &&
  pairOK t20 t73 &&
  pairOK t20 t74 &&
  pairOK t20 t75 &&
  pairOK t20 t76 &&
  pairOK t21 t22 &&
  pairOK t21 t23 &&
  pairOK t21 t24 &&
  pairOK t21 t25 &&
  pairOK t21 t26 &&
  pairOK t21 t27 &&
  pairOK t21 t28 &&
  pairOK t21 t29 &&
  pairOK t21 t30 &&
  pairOK t21 t31 &&
  pairOK t21 t32 &&
  pairOK t21 t33 &&
  pairOK t21 t34 &&
  pairOK t21 t35 &&
  pairOK t21 t36 &&
  pairOK t21 t37 &&
  pairOK t21 t38 &&
  pairOK t21 t39 &&
  pairOK t21 t40 &&
  pairOK t21 t41 &&
  pairOK t21 t42 &&
  pairOK t21 t43) = true
theorem q21 : Q21 := by unfold Q21; decide
def Q22 : Prop := (
  pairOK t21 t44 &&
  pairOK t21 t45 &&
  pairOK t21 t46 &&
  pairOK t21 t47 &&
  pairOK t21 t48 &&
  pairOK t21 t49 &&
  pairOK t21 t50 &&
  pairOK t21 t51 &&
  pairOK t21 t52 &&
  pairOK t21 t53 &&
  pairOK t21 t54 &&
  pairOK t21 t55 &&
  pairOK t21 t56 &&
  pairOK t21 t57 &&
  pairOK t21 t58 &&
  pairOK t21 t59 &&
  pairOK t21 t60 &&
  pairOK t21 t61 &&
  pairOK t21 t62 &&
  pairOK t21 t63 &&
  pairOK t21 t64 &&
  pairOK t21 t65 &&
  pairOK t21 t66 &&
  pairOK t21 t67 &&
  pairOK t21 t68 &&
  pairOK t21 t69 &&
  pairOK t21 t70 &&
  pairOK t21 t71 &&
  pairOK t21 t72 &&
  pairOK t21 t73 &&
  pairOK t21 t74 &&
  pairOK t21 t75 &&
  pairOK t21 t76 &&
  pairOK t22 t23 &&
  pairOK t22 t24 &&
  pairOK t22 t25 &&
  pairOK t22 t26 &&
  pairOK t22 t27 &&
  pairOK t22 t28 &&
  pairOK t22 t29 &&
  pairOK t22 t30 &&
  pairOK t22 t31 &&
  pairOK t22 t32 &&
  pairOK t22 t33 &&
  pairOK t22 t34 &&
  pairOK t22 t35 &&
  pairOK t22 t36 &&
  pairOK t22 t37 &&
  pairOK t22 t38 &&
  pairOK t22 t39 &&
  pairOK t22 t40 &&
  pairOK t22 t41 &&
  pairOK t22 t42 &&
  pairOK t22 t43 &&
  pairOK t22 t44 &&
  pairOK t22 t45 &&
  pairOK t22 t46 &&
  pairOK t22 t47 &&
  pairOK t22 t48 &&
  pairOK t22 t49 &&
  pairOK t22 t50 &&
  pairOK t22 t51 &&
  pairOK t22 t52 &&
  pairOK t22 t53) = true
theorem q22 : Q22 := by unfold Q22; decide
def Q23 : Prop := (
  pairOK t22 t54 &&
  pairOK t22 t55 &&
  pairOK t22 t56 &&
  pairOK t22 t57 &&
  pairOK t22 t58 &&
  pairOK t22 t59 &&
  pairOK t22 t60 &&
  pairOK t22 t61 &&
  pairOK t22 t62 &&
  pairOK t22 t63 &&
  pairOK t22 t64 &&
  pairOK t22 t65 &&
  pairOK t22 t66 &&
  pairOK t22 t67 &&
  pairOK t22 t68 &&
  pairOK t22 t69 &&
  pairOK t22 t70 &&
  pairOK t22 t71 &&
  pairOK t22 t72 &&
  pairOK t22 t73 &&
  pairOK t22 t74 &&
  pairOK t22 t75 &&
  pairOK t22 t76 &&
  pairOK t23 t24 &&
  pairOK t23 t25 &&
  pairOK t23 t26 &&
  pairOK t23 t27 &&
  pairOK t23 t28 &&
  pairOK t23 t29 &&
  pairOK t23 t30 &&
  pairOK t23 t31 &&
  pairOK t23 t32 &&
  pairOK t23 t33 &&
  pairOK t23 t34 &&
  pairOK t23 t35 &&
  pairOK t23 t36 &&
  pairOK t23 t37 &&
  pairOK t23 t38 &&
  pairOK t23 t39 &&
  pairOK t23 t40 &&
  pairOK t23 t41 &&
  pairOK t23 t42 &&
  pairOK t23 t43 &&
  pairOK t23 t44 &&
  pairOK t23 t45 &&
  pairOK t23 t46 &&
  pairOK t23 t47 &&
  pairOK t23 t48 &&
  pairOK t23 t49 &&
  pairOK t23 t50 &&
  pairOK t23 t51 &&
  pairOK t23 t52 &&
  pairOK t23 t53 &&
  pairOK t23 t54 &&
  pairOK t23 t55 &&
  pairOK t23 t56 &&
  pairOK t23 t57 &&
  pairOK t23 t58 &&
  pairOK t23 t59 &&
  pairOK t23 t60 &&
  pairOK t23 t61 &&
  pairOK t23 t62 &&
  pairOK t23 t63 &&
  pairOK t23 t64) = true
theorem q23 : Q23 := by unfold Q23; decide
def Q24 : Prop := (
  pairOK t23 t65 &&
  pairOK t23 t66 &&
  pairOK t23 t67 &&
  pairOK t23 t68 &&
  pairOK t23 t69 &&
  pairOK t23 t70 &&
  pairOK t23 t71 &&
  pairOK t23 t72 &&
  pairOK t23 t73 &&
  pairOK t23 t74 &&
  pairOK t23 t75 &&
  pairOK t23 t76 &&
  pairOK t24 t25 &&
  pairOK t24 t26 &&
  pairOK t24 t27 &&
  pairOK t24 t28 &&
  pairOK t24 t29 &&
  pairOK t24 t30 &&
  pairOK t24 t31 &&
  pairOK t24 t32 &&
  pairOK t24 t33 &&
  pairOK t24 t34 &&
  pairOK t24 t35 &&
  pairOK t24 t36 &&
  pairOK t24 t37 &&
  pairOK t24 t38 &&
  pairOK t24 t39 &&
  pairOK t24 t40 &&
  pairOK t24 t41 &&
  pairOK t24 t42 &&
  pairOK t24 t43 &&
  pairOK t24 t44 &&
  pairOK t24 t45 &&
  pairOK t24 t46 &&
  pairOK t24 t47 &&
  pairOK t24 t48 &&
  pairOK t24 t49 &&
  pairOK t24 t50 &&
  pairOK t24 t51 &&
  pairOK t24 t52 &&
  pairOK t24 t53 &&
  pairOK t24 t54 &&
  pairOK t24 t55 &&
  pairOK t24 t56 &&
  pairOK t24 t57 &&
  pairOK t24 t58 &&
  pairOK t24 t59 &&
  pairOK t24 t60 &&
  pairOK t24 t61 &&
  pairOK t24 t62 &&
  pairOK t24 t63 &&
  pairOK t24 t64 &&
  pairOK t24 t65 &&
  pairOK t24 t66 &&
  pairOK t24 t67 &&
  pairOK t24 t68 &&
  pairOK t24 t69 &&
  pairOK t24 t70 &&
  pairOK t24 t71 &&
  pairOK t24 t72 &&
  pairOK t24 t73 &&
  pairOK t24 t74 &&
  pairOK t24 t75 &&
  pairOK t24 t76) = true
theorem q24 : Q24 := by unfold Q24; decide
def Q25 : Prop := (
  pairOK t25 t26 &&
  pairOK t25 t27 &&
  pairOK t25 t28 &&
  pairOK t25 t29 &&
  pairOK t25 t30 &&
  pairOK t25 t31 &&
  pairOK t25 t32 &&
  pairOK t25 t33 &&
  pairOK t25 t34 &&
  pairOK t25 t35 &&
  pairOK t25 t36 &&
  pairOK t25 t37 &&
  pairOK t25 t38 &&
  pairOK t25 t39 &&
  pairOK t25 t40 &&
  pairOK t25 t41 &&
  pairOK t25 t42 &&
  pairOK t25 t43 &&
  pairOK t25 t44 &&
  pairOK t25 t45 &&
  pairOK t25 t46 &&
  pairOK t25 t47 &&
  pairOK t25 t48 &&
  pairOK t25 t49 &&
  pairOK t25 t50 &&
  pairOK t25 t51 &&
  pairOK t25 t52 &&
  pairOK t25 t53 &&
  pairOK t25 t54 &&
  pairOK t25 t55 &&
  pairOK t25 t56 &&
  pairOK t25 t57 &&
  pairOK t25 t58 &&
  pairOK t25 t59 &&
  pairOK t25 t60 &&
  pairOK t25 t61 &&
  pairOK t25 t62 &&
  pairOK t25 t63 &&
  pairOK t25 t64 &&
  pairOK t25 t65 &&
  pairOK t25 t66 &&
  pairOK t25 t67 &&
  pairOK t25 t68 &&
  pairOK t25 t69 &&
  pairOK t25 t70 &&
  pairOK t25 t71 &&
  pairOK t25 t72 &&
  pairOK t25 t73 &&
  pairOK t25 t74 &&
  pairOK t25 t75 &&
  pairOK t25 t76 &&
  pairOK t26 t27 &&
  pairOK t26 t28 &&
  pairOK t26 t29 &&
  pairOK t26 t30 &&
  pairOK t26 t31 &&
  pairOK t26 t32 &&
  pairOK t26 t33 &&
  pairOK t26 t34 &&
  pairOK t26 t35 &&
  pairOK t26 t36 &&
  pairOK t26 t37 &&
  pairOK t26 t38 &&
  pairOK t26 t39) = true
theorem q25 : Q25 := by unfold Q25; decide
def Q26 : Prop := (
  pairOK t26 t40 &&
  pairOK t26 t41 &&
  pairOK t26 t42 &&
  pairOK t26 t43 &&
  pairOK t26 t44 &&
  pairOK t26 t45 &&
  pairOK t26 t46 &&
  pairOK t26 t47 &&
  pairOK t26 t48 &&
  pairOK t26 t49 &&
  pairOK t26 t50 &&
  pairOK t26 t51 &&
  pairOK t26 t52 &&
  pairOK t26 t53 &&
  pairOK t26 t54 &&
  pairOK t26 t55 &&
  pairOK t26 t56 &&
  pairOK t26 t57 &&
  pairOK t26 t58 &&
  pairOK t26 t59 &&
  pairOK t26 t60 &&
  pairOK t26 t61 &&
  pairOK t26 t62 &&
  pairOK t26 t63 &&
  pairOK t26 t64 &&
  pairOK t26 t65 &&
  pairOK t26 t66 &&
  pairOK t26 t67 &&
  pairOK t26 t68 &&
  pairOK t26 t69 &&
  pairOK t26 t70 &&
  pairOK t26 t71 &&
  pairOK t26 t72 &&
  pairOK t26 t73 &&
  pairOK t26 t74 &&
  pairOK t26 t75 &&
  pairOK t26 t76 &&
  pairOK t27 t28 &&
  pairOK t27 t29 &&
  pairOK t27 t30 &&
  pairOK t27 t31 &&
  pairOK t27 t32 &&
  pairOK t27 t33 &&
  pairOK t27 t34 &&
  pairOK t27 t35 &&
  pairOK t27 t36 &&
  pairOK t27 t37 &&
  pairOK t27 t38 &&
  pairOK t27 t39 &&
  pairOK t27 t40 &&
  pairOK t27 t41 &&
  pairOK t27 t42 &&
  pairOK t27 t43 &&
  pairOK t27 t44 &&
  pairOK t27 t45 &&
  pairOK t27 t46 &&
  pairOK t27 t47 &&
  pairOK t27 t48 &&
  pairOK t27 t49 &&
  pairOK t27 t50 &&
  pairOK t27 t51 &&
  pairOK t27 t52 &&
  pairOK t27 t53 &&
  pairOK t27 t54) = true
theorem q26 : Q26 := by unfold Q26; decide
def Q27 : Prop := (
  pairOK t27 t55 &&
  pairOK t27 t56 &&
  pairOK t27 t57 &&
  pairOK t27 t58 &&
  pairOK t27 t59 &&
  pairOK t27 t60 &&
  pairOK t27 t61 &&
  pairOK t27 t62 &&
  pairOK t27 t63 &&
  pairOK t27 t64 &&
  pairOK t27 t65 &&
  pairOK t27 t66 &&
  pairOK t27 t67 &&
  pairOK t27 t68 &&
  pairOK t27 t69 &&
  pairOK t27 t70 &&
  pairOK t27 t71 &&
  pairOK t27 t72 &&
  pairOK t27 t73 &&
  pairOK t27 t74 &&
  pairOK t27 t75 &&
  pairOK t27 t76 &&
  pairOK t28 t29 &&
  pairOK t28 t30 &&
  pairOK t28 t31 &&
  pairOK t28 t32 &&
  pairOK t28 t33 &&
  pairOK t28 t34 &&
  pairOK t28 t35 &&
  pairOK t28 t36 &&
  pairOK t28 t37 &&
  pairOK t28 t38 &&
  pairOK t28 t39 &&
  pairOK t28 t40 &&
  pairOK t28 t41 &&
  pairOK t28 t42 &&
  pairOK t28 t43 &&
  pairOK t28 t44 &&
  pairOK t28 t45 &&
  pairOK t28 t46 &&
  pairOK t28 t47 &&
  pairOK t28 t48 &&
  pairOK t28 t49 &&
  pairOK t28 t50 &&
  pairOK t28 t51 &&
  pairOK t28 t52 &&
  pairOK t28 t53 &&
  pairOK t28 t54 &&
  pairOK t28 t55 &&
  pairOK t28 t56 &&
  pairOK t28 t57 &&
  pairOK t28 t58 &&
  pairOK t28 t59 &&
  pairOK t28 t60 &&
  pairOK t28 t61 &&
  pairOK t28 t62 &&
  pairOK t28 t63 &&
  pairOK t28 t64 &&
  pairOK t28 t65 &&
  pairOK t28 t66 &&
  pairOK t28 t67 &&
  pairOK t28 t68 &&
  pairOK t28 t69 &&
  pairOK t28 t70) = true
theorem q27 : Q27 := by unfold Q27; decide
def Q28 : Prop := (
  pairOK t28 t71 &&
  pairOK t28 t72 &&
  pairOK t28 t73 &&
  pairOK t28 t74 &&
  pairOK t28 t75 &&
  pairOK t28 t76 &&
  pairOK t29 t30 &&
  pairOK t29 t31 &&
  pairOK t29 t32 &&
  pairOK t29 t33 &&
  pairOK t29 t34 &&
  pairOK t29 t35 &&
  pairOK t29 t36 &&
  pairOK t29 t37 &&
  pairOK t29 t38 &&
  pairOK t29 t39 &&
  pairOK t29 t40 &&
  pairOK t29 t41 &&
  pairOK t29 t42 &&
  pairOK t29 t43 &&
  pairOK t29 t44 &&
  pairOK t29 t45 &&
  pairOK t29 t46 &&
  pairOK t29 t47 &&
  pairOK t29 t48 &&
  pairOK t29 t49 &&
  pairOK t29 t50 &&
  pairOK t29 t51 &&
  pairOK t29 t52 &&
  pairOK t29 t53 &&
  pairOK t29 t54 &&
  pairOK t29 t55 &&
  pairOK t29 t56 &&
  pairOK t29 t57 &&
  pairOK t29 t58 &&
  pairOK t29 t59 &&
  pairOK t29 t60 &&
  pairOK t29 t61 &&
  pairOK t29 t62 &&
  pairOK t29 t63 &&
  pairOK t29 t64 &&
  pairOK t29 t65 &&
  pairOK t29 t66 &&
  pairOK t29 t67 &&
  pairOK t29 t68 &&
  pairOK t29 t69 &&
  pairOK t29 t70 &&
  pairOK t29 t71 &&
  pairOK t29 t72 &&
  pairOK t29 t73 &&
  pairOK t29 t74 &&
  pairOK t29 t75 &&
  pairOK t29 t76 &&
  pairOK t30 t31 &&
  pairOK t30 t32 &&
  pairOK t30 t33 &&
  pairOK t30 t34 &&
  pairOK t30 t35 &&
  pairOK t30 t36 &&
  pairOK t30 t37 &&
  pairOK t30 t38 &&
  pairOK t30 t39 &&
  pairOK t30 t40 &&
  pairOK t30 t41) = true
theorem q28 : Q28 := by unfold Q28; decide
def Q29 : Prop := (
  pairOK t30 t42 &&
  pairOK t30 t43 &&
  pairOK t30 t44 &&
  pairOK t30 t45 &&
  pairOK t30 t46 &&
  pairOK t30 t47 &&
  pairOK t30 t48 &&
  pairOK t30 t49 &&
  pairOK t30 t50 &&
  pairOK t30 t51 &&
  pairOK t30 t52 &&
  pairOK t30 t53 &&
  pairOK t30 t54 &&
  pairOK t30 t55 &&
  pairOK t30 t56 &&
  pairOK t30 t57 &&
  pairOK t30 t58 &&
  pairOK t30 t59 &&
  pairOK t30 t60 &&
  pairOK t30 t61 &&
  pairOK t30 t62 &&
  pairOK t30 t63 &&
  pairOK t30 t64 &&
  pairOK t30 t65 &&
  pairOK t30 t66 &&
  pairOK t30 t67 &&
  pairOK t30 t68 &&
  pairOK t30 t69 &&
  pairOK t30 t70 &&
  pairOK t30 t71 &&
  pairOK t30 t72 &&
  pairOK t30 t73 &&
  pairOK t30 t74 &&
  pairOK t30 t75 &&
  pairOK t30 t76 &&
  pairOK t31 t32 &&
  pairOK t31 t33 &&
  pairOK t31 t34 &&
  pairOK t31 t35 &&
  pairOK t31 t36 &&
  pairOK t31 t37 &&
  pairOK t31 t38 &&
  pairOK t31 t39 &&
  pairOK t31 t40 &&
  pairOK t31 t41 &&
  pairOK t31 t42 &&
  pairOK t31 t43 &&
  pairOK t31 t44 &&
  pairOK t31 t45 &&
  pairOK t31 t46 &&
  pairOK t31 t47 &&
  pairOK t31 t48 &&
  pairOK t31 t49 &&
  pairOK t31 t50 &&
  pairOK t31 t51 &&
  pairOK t31 t52 &&
  pairOK t31 t53 &&
  pairOK t31 t54 &&
  pairOK t31 t55 &&
  pairOK t31 t56 &&
  pairOK t31 t57 &&
  pairOK t31 t58 &&
  pairOK t31 t59 &&
  pairOK t31 t60) = true
theorem q29 : Q29 := by unfold Q29; decide
def Q30 : Prop := (
  pairOK t31 t61 &&
  pairOK t31 t62 &&
  pairOK t31 t63 &&
  pairOK t31 t64 &&
  pairOK t31 t65 &&
  pairOK t31 t66 &&
  pairOK t31 t67 &&
  pairOK t31 t68 &&
  pairOK t31 t69 &&
  pairOK t31 t70 &&
  pairOK t31 t71 &&
  pairOK t31 t72 &&
  pairOK t31 t73 &&
  pairOK t31 t74 &&
  pairOK t31 t75 &&
  pairOK t31 t76 &&
  pairOK t32 t33 &&
  pairOK t32 t34 &&
  pairOK t32 t35 &&
  pairOK t32 t36 &&
  pairOK t32 t37 &&
  pairOK t32 t38 &&
  pairOK t32 t39 &&
  pairOK t32 t40 &&
  pairOK t32 t41 &&
  pairOK t32 t42 &&
  pairOK t32 t43 &&
  pairOK t32 t44 &&
  pairOK t32 t45 &&
  pairOK t32 t46 &&
  pairOK t32 t47 &&
  pairOK t32 t48 &&
  pairOK t32 t49 &&
  pairOK t32 t50 &&
  pairOK t32 t51 &&
  pairOK t32 t52 &&
  pairOK t32 t53 &&
  pairOK t32 t54 &&
  pairOK t32 t55 &&
  pairOK t32 t56 &&
  pairOK t32 t57 &&
  pairOK t32 t58 &&
  pairOK t32 t59 &&
  pairOK t32 t60 &&
  pairOK t32 t61 &&
  pairOK t32 t62 &&
  pairOK t32 t63 &&
  pairOK t32 t64 &&
  pairOK t32 t65 &&
  pairOK t32 t66 &&
  pairOK t32 t67 &&
  pairOK t32 t68 &&
  pairOK t32 t69 &&
  pairOK t32 t70 &&
  pairOK t32 t71 &&
  pairOK t32 t72 &&
  pairOK t32 t73 &&
  pairOK t32 t74 &&
  pairOK t32 t75 &&
  pairOK t32 t76 &&
  pairOK t33 t34 &&
  pairOK t33 t35 &&
  pairOK t33 t36 &&
  pairOK t33 t37) = true
theorem q30 : Q30 := by unfold Q30; decide
def Q31 : Prop := (
  pairOK t33 t38 &&
  pairOK t33 t39 &&
  pairOK t33 t40 &&
  pairOK t33 t41 &&
  pairOK t33 t42 &&
  pairOK t33 t43 &&
  pairOK t33 t44 &&
  pairOK t33 t45 &&
  pairOK t33 t46 &&
  pairOK t33 t47 &&
  pairOK t33 t48 &&
  pairOK t33 t49 &&
  pairOK t33 t50 &&
  pairOK t33 t51 &&
  pairOK t33 t52 &&
  pairOK t33 t53 &&
  pairOK t33 t54 &&
  pairOK t33 t55 &&
  pairOK t33 t56 &&
  pairOK t33 t57 &&
  pairOK t33 t58 &&
  pairOK t33 t59 &&
  pairOK t33 t60 &&
  pairOK t33 t61 &&
  pairOK t33 t62 &&
  pairOK t33 t63 &&
  pairOK t33 t64 &&
  pairOK t33 t65 &&
  pairOK t33 t66 &&
  pairOK t33 t67 &&
  pairOK t33 t68 &&
  pairOK t33 t69 &&
  pairOK t33 t70 &&
  pairOK t33 t71 &&
  pairOK t33 t72 &&
  pairOK t33 t73 &&
  pairOK t33 t74 &&
  pairOK t33 t75 &&
  pairOK t33 t76 &&
  pairOK t34 t35 &&
  pairOK t34 t36 &&
  pairOK t34 t37 &&
  pairOK t34 t38 &&
  pairOK t34 t39 &&
  pairOK t34 t40 &&
  pairOK t34 t41 &&
  pairOK t34 t42 &&
  pairOK t34 t43 &&
  pairOK t34 t44 &&
  pairOK t34 t45 &&
  pairOK t34 t46 &&
  pairOK t34 t47 &&
  pairOK t34 t48 &&
  pairOK t34 t49 &&
  pairOK t34 t50 &&
  pairOK t34 t51 &&
  pairOK t34 t52 &&
  pairOK t34 t53 &&
  pairOK t34 t54 &&
  pairOK t34 t55 &&
  pairOK t34 t56 &&
  pairOK t34 t57 &&
  pairOK t34 t58 &&
  pairOK t34 t59) = true
theorem q31 : Q31 := by unfold Q31; decide
def Q32 : Prop := (
  pairOK t34 t60 &&
  pairOK t34 t61 &&
  pairOK t34 t62 &&
  pairOK t34 t63 &&
  pairOK t34 t64 &&
  pairOK t34 t65 &&
  pairOK t34 t66 &&
  pairOK t34 t67 &&
  pairOK t34 t68 &&
  pairOK t34 t69 &&
  pairOK t34 t70 &&
  pairOK t34 t71 &&
  pairOK t34 t72 &&
  pairOK t34 t73 &&
  pairOK t34 t74 &&
  pairOK t34 t75 &&
  pairOK t34 t76 &&
  pairOK t35 t36 &&
  pairOK t35 t37 &&
  pairOK t35 t38 &&
  pairOK t35 t39 &&
  pairOK t35 t40 &&
  pairOK t35 t41 &&
  pairOK t35 t42 &&
  pairOK t35 t43 &&
  pairOK t35 t44 &&
  pairOK t35 t45 &&
  pairOK t35 t46 &&
  pairOK t35 t47 &&
  pairOK t35 t48 &&
  pairOK t35 t49 &&
  pairOK t35 t50 &&
  pairOK t35 t51 &&
  pairOK t35 t52 &&
  pairOK t35 t53 &&
  pairOK t35 t54 &&
  pairOK t35 t55 &&
  pairOK t35 t56 &&
  pairOK t35 t57 &&
  pairOK t35 t58 &&
  pairOK t35 t59 &&
  pairOK t35 t60 &&
  pairOK t35 t61 &&
  pairOK t35 t62 &&
  pairOK t35 t63 &&
  pairOK t35 t64 &&
  pairOK t35 t65 &&
  pairOK t35 t66 &&
  pairOK t35 t67 &&
  pairOK t35 t68 &&
  pairOK t35 t69 &&
  pairOK t35 t70 &&
  pairOK t35 t71 &&
  pairOK t35 t72 &&
  pairOK t35 t73 &&
  pairOK t35 t74 &&
  pairOK t35 t75 &&
  pairOK t35 t76 &&
  pairOK t36 t37 &&
  pairOK t36 t38 &&
  pairOK t36 t39 &&
  pairOK t36 t40 &&
  pairOK t36 t41 &&
  pairOK t36 t42) = true
theorem q32 : Q32 := by unfold Q32; decide
def Q33 : Prop := (
  pairOK t36 t43 &&
  pairOK t36 t44 &&
  pairOK t36 t45 &&
  pairOK t36 t46 &&
  pairOK t36 t47 &&
  pairOK t36 t48 &&
  pairOK t36 t49 &&
  pairOK t36 t50 &&
  pairOK t36 t51 &&
  pairOK t36 t52 &&
  pairOK t36 t53 &&
  pairOK t36 t54 &&
  pairOK t36 t55 &&
  pairOK t36 t56 &&
  pairOK t36 t57 &&
  pairOK t36 t58 &&
  pairOK t36 t59 &&
  pairOK t36 t60 &&
  pairOK t36 t61 &&
  pairOK t36 t62 &&
  pairOK t36 t63 &&
  pairOK t36 t64 &&
  pairOK t36 t65 &&
  pairOK t36 t66 &&
  pairOK t36 t67 &&
  pairOK t36 t68 &&
  pairOK t36 t69 &&
  pairOK t36 t70 &&
  pairOK t36 t71 &&
  pairOK t36 t72 &&
  pairOK t36 t73 &&
  pairOK t36 t74 &&
  pairOK t36 t75 &&
  pairOK t36 t76 &&
  pairOK t37 t38 &&
  pairOK t37 t39 &&
  pairOK t37 t40 &&
  pairOK t37 t41 &&
  pairOK t37 t42 &&
  pairOK t37 t43 &&
  pairOK t37 t44 &&
  pairOK t37 t45 &&
  pairOK t37 t46 &&
  pairOK t37 t47 &&
  pairOK t37 t48 &&
  pairOK t37 t49 &&
  pairOK t37 t50 &&
  pairOK t37 t51 &&
  pairOK t37 t52 &&
  pairOK t37 t53 &&
  pairOK t37 t54 &&
  pairOK t37 t55 &&
  pairOK t37 t56 &&
  pairOK t37 t57 &&
  pairOK t37 t58 &&
  pairOK t37 t59 &&
  pairOK t37 t60 &&
  pairOK t37 t61 &&
  pairOK t37 t62 &&
  pairOK t37 t63 &&
  pairOK t37 t64 &&
  pairOK t37 t65 &&
  pairOK t37 t66 &&
  pairOK t37 t67) = true
theorem q33 : Q33 := by unfold Q33; decide
def Q34 : Prop := (
  pairOK t37 t68 &&
  pairOK t37 t69 &&
  pairOK t37 t70 &&
  pairOK t37 t71 &&
  pairOK t37 t72 &&
  pairOK t37 t73 &&
  pairOK t37 t74 &&
  pairOK t37 t75 &&
  pairOK t37 t76 &&
  pairOK t38 t39 &&
  pairOK t38 t40 &&
  pairOK t38 t41 &&
  pairOK t38 t42 &&
  pairOK t38 t43 &&
  pairOK t38 t44 &&
  pairOK t38 t45 &&
  pairOK t38 t46 &&
  pairOK t38 t47 &&
  pairOK t38 t48 &&
  pairOK t38 t49 &&
  pairOK t38 t50 &&
  pairOK t38 t51 &&
  pairOK t38 t52 &&
  pairOK t38 t53 &&
  pairOK t38 t54 &&
  pairOK t38 t55 &&
  pairOK t38 t56 &&
  pairOK t38 t57 &&
  pairOK t38 t58 &&
  pairOK t38 t59 &&
  pairOK t38 t60 &&
  pairOK t38 t61 &&
  pairOK t38 t62 &&
  pairOK t38 t63 &&
  pairOK t38 t64 &&
  pairOK t38 t65 &&
  pairOK t38 t66 &&
  pairOK t38 t67 &&
  pairOK t38 t68 &&
  pairOK t38 t69 &&
  pairOK t38 t70 &&
  pairOK t38 t71 &&
  pairOK t38 t72 &&
  pairOK t38 t73 &&
  pairOK t38 t74 &&
  pairOK t38 t75 &&
  pairOK t38 t76 &&
  pairOK t39 t40 &&
  pairOK t39 t41 &&
  pairOK t39 t42 &&
  pairOK t39 t43 &&
  pairOK t39 t44 &&
  pairOK t39 t45 &&
  pairOK t39 t46 &&
  pairOK t39 t47 &&
  pairOK t39 t48 &&
  pairOK t39 t49 &&
  pairOK t39 t50 &&
  pairOK t39 t51 &&
  pairOK t39 t52 &&
  pairOK t39 t53 &&
  pairOK t39 t54 &&
  pairOK t39 t55 &&
  pairOK t39 t56) = true
theorem q34 : Q34 := by unfold Q34; decide
def Q35 : Prop := (
  pairOK t39 t57 &&
  pairOK t39 t58 &&
  pairOK t39 t59 &&
  pairOK t39 t60 &&
  pairOK t39 t61 &&
  pairOK t39 t62 &&
  pairOK t39 t63 &&
  pairOK t39 t64 &&
  pairOK t39 t65 &&
  pairOK t39 t66 &&
  pairOK t39 t67 &&
  pairOK t39 t68 &&
  pairOK t39 t69 &&
  pairOK t39 t70 &&
  pairOK t39 t71 &&
  pairOK t39 t72 &&
  pairOK t39 t73 &&
  pairOK t39 t74 &&
  pairOK t39 t75 &&
  pairOK t39 t76 &&
  pairOK t40 t41 &&
  pairOK t40 t42 &&
  pairOK t40 t43 &&
  pairOK t40 t44 &&
  pairOK t40 t45 &&
  pairOK t40 t46 &&
  pairOK t40 t47 &&
  pairOK t40 t48 &&
  pairOK t40 t49 &&
  pairOK t40 t50 &&
  pairOK t40 t51 &&
  pairOK t40 t52 &&
  pairOK t40 t53 &&
  pairOK t40 t54 &&
  pairOK t40 t55 &&
  pairOK t40 t56 &&
  pairOK t40 t57 &&
  pairOK t40 t58 &&
  pairOK t40 t59 &&
  pairOK t40 t60 &&
  pairOK t40 t61 &&
  pairOK t40 t62 &&
  pairOK t40 t63 &&
  pairOK t40 t64 &&
  pairOK t40 t65 &&
  pairOK t40 t66 &&
  pairOK t40 t67 &&
  pairOK t40 t68 &&
  pairOK t40 t69 &&
  pairOK t40 t70 &&
  pairOK t40 t71 &&
  pairOK t40 t72 &&
  pairOK t40 t73 &&
  pairOK t40 t74 &&
  pairOK t40 t75 &&
  pairOK t40 t76 &&
  pairOK t41 t42 &&
  pairOK t41 t43 &&
  pairOK t41 t44 &&
  pairOK t41 t45 &&
  pairOK t41 t46 &&
  pairOK t41 t47 &&
  pairOK t41 t48 &&
  pairOK t41 t49) = true
theorem q35 : Q35 := by unfold Q35; decide
def Q36 : Prop := (
  pairOK t41 t50 &&
  pairOK t41 t51 &&
  pairOK t41 t52 &&
  pairOK t41 t53 &&
  pairOK t41 t54 &&
  pairOK t41 t55 &&
  pairOK t41 t56 &&
  pairOK t41 t57 &&
  pairOK t41 t58 &&
  pairOK t41 t59 &&
  pairOK t41 t60 &&
  pairOK t41 t61 &&
  pairOK t41 t62 &&
  pairOK t41 t63 &&
  pairOK t41 t64 &&
  pairOK t41 t65 &&
  pairOK t41 t66 &&
  pairOK t41 t67 &&
  pairOK t41 t68 &&
  pairOK t41 t69 &&
  pairOK t41 t70 &&
  pairOK t41 t71 &&
  pairOK t41 t72 &&
  pairOK t41 t73 &&
  pairOK t41 t74 &&
  pairOK t41 t75 &&
  pairOK t41 t76 &&
  pairOK t42 t43 &&
  pairOK t42 t44 &&
  pairOK t42 t45 &&
  pairOK t42 t46 &&
  pairOK t42 t47 &&
  pairOK t42 t48 &&
  pairOK t42 t49 &&
  pairOK t42 t50 &&
  pairOK t42 t51 &&
  pairOK t42 t52 &&
  pairOK t42 t53 &&
  pairOK t42 t54 &&
  pairOK t42 t55 &&
  pairOK t42 t56 &&
  pairOK t42 t57 &&
  pairOK t42 t58 &&
  pairOK t42 t59 &&
  pairOK t42 t60 &&
  pairOK t42 t61 &&
  pairOK t42 t62 &&
  pairOK t42 t63 &&
  pairOK t42 t64 &&
  pairOK t42 t65 &&
  pairOK t42 t66 &&
  pairOK t42 t67 &&
  pairOK t42 t68 &&
  pairOK t42 t69 &&
  pairOK t42 t70 &&
  pairOK t42 t71 &&
  pairOK t42 t72 &&
  pairOK t42 t73 &&
  pairOK t42 t74 &&
  pairOK t42 t75 &&
  pairOK t42 t76 &&
  pairOK t43 t44 &&
  pairOK t43 t45 &&
  pairOK t43 t46) = true
theorem q36 : Q36 := by unfold Q36; decide
def Q37 : Prop := (
  pairOK t43 t47 &&
  pairOK t43 t48 &&
  pairOK t43 t49 &&
  pairOK t43 t50 &&
  pairOK t43 t51 &&
  pairOK t43 t52 &&
  pairOK t43 t53 &&
  pairOK t43 t54 &&
  pairOK t43 t55 &&
  pairOK t43 t56 &&
  pairOK t43 t57 &&
  pairOK t43 t58 &&
  pairOK t43 t59 &&
  pairOK t43 t60 &&
  pairOK t43 t61 &&
  pairOK t43 t62 &&
  pairOK t43 t63 &&
  pairOK t43 t64 &&
  pairOK t43 t65 &&
  pairOK t43 t66 &&
  pairOK t43 t67 &&
  pairOK t43 t68 &&
  pairOK t43 t69 &&
  pairOK t43 t70 &&
  pairOK t43 t71 &&
  pairOK t43 t72 &&
  pairOK t43 t73 &&
  pairOK t43 t74 &&
  pairOK t43 t75 &&
  pairOK t43 t76 &&
  pairOK t44 t45 &&
  pairOK t44 t46 &&
  pairOK t44 t47 &&
  pairOK t44 t48 &&
  pairOK t44 t49 &&
  pairOK t44 t50 &&
  pairOK t44 t51 &&
  pairOK t44 t52 &&
  pairOK t44 t53 &&
  pairOK t44 t54 &&
  pairOK t44 t55 &&
  pairOK t44 t56 &&
  pairOK t44 t57 &&
  pairOK t44 t58 &&
  pairOK t44 t59 &&
  pairOK t44 t60 &&
  pairOK t44 t61 &&
  pairOK t44 t62 &&
  pairOK t44 t63 &&
  pairOK t44 t64 &&
  pairOK t44 t65 &&
  pairOK t44 t66 &&
  pairOK t44 t67 &&
  pairOK t44 t68 &&
  pairOK t44 t69 &&
  pairOK t44 t70 &&
  pairOK t44 t71 &&
  pairOK t44 t72 &&
  pairOK t44 t73 &&
  pairOK t44 t74 &&
  pairOK t44 t75 &&
  pairOK t44 t76 &&
  pairOK t45 t46 &&
  pairOK t45 t47) = true
theorem q37 : Q37 := by unfold Q37; decide
def Q38 : Prop := (
  pairOK t45 t48 &&
  pairOK t45 t49 &&
  pairOK t45 t50 &&
  pairOK t45 t51 &&
  pairOK t45 t52 &&
  pairOK t45 t53 &&
  pairOK t45 t54 &&
  pairOK t45 t55 &&
  pairOK t45 t56 &&
  pairOK t45 t57 &&
  pairOK t45 t58 &&
  pairOK t45 t59 &&
  pairOK t45 t60 &&
  pairOK t45 t61 &&
  pairOK t45 t62 &&
  pairOK t45 t63 &&
  pairOK t45 t64 &&
  pairOK t45 t65 &&
  pairOK t45 t66 &&
  pairOK t45 t67 &&
  pairOK t45 t68 &&
  pairOK t45 t69 &&
  pairOK t45 t70 &&
  pairOK t45 t71 &&
  pairOK t45 t72 &&
  pairOK t45 t73 &&
  pairOK t45 t74 &&
  pairOK t45 t75 &&
  pairOK t45 t76 &&
  pairOK t46 t47 &&
  pairOK t46 t48 &&
  pairOK t46 t49 &&
  pairOK t46 t50 &&
  pairOK t46 t51 &&
  pairOK t46 t52 &&
  pairOK t46 t53 &&
  pairOK t46 t54 &&
  pairOK t46 t55 &&
  pairOK t46 t56 &&
  pairOK t46 t57 &&
  pairOK t46 t58 &&
  pairOK t46 t59 &&
  pairOK t46 t60 &&
  pairOK t46 t61 &&
  pairOK t46 t62 &&
  pairOK t46 t63 &&
  pairOK t46 t64 &&
  pairOK t46 t65 &&
  pairOK t46 t66 &&
  pairOK t46 t67 &&
  pairOK t46 t68 &&
  pairOK t46 t69 &&
  pairOK t46 t70 &&
  pairOK t46 t71 &&
  pairOK t46 t72 &&
  pairOK t46 t73 &&
  pairOK t46 t74 &&
  pairOK t46 t75 &&
  pairOK t46 t76 &&
  pairOK t47 t48 &&
  pairOK t47 t49 &&
  pairOK t47 t50 &&
  pairOK t47 t51 &&
  pairOK t47 t52) = true
theorem q38 : Q38 := by unfold Q38; decide
def Q39 : Prop := (
  pairOK t47 t53 &&
  pairOK t47 t54 &&
  pairOK t47 t55 &&
  pairOK t47 t56 &&
  pairOK t47 t57 &&
  pairOK t47 t58 &&
  pairOK t47 t59 &&
  pairOK t47 t60 &&
  pairOK t47 t61 &&
  pairOK t47 t62 &&
  pairOK t47 t63 &&
  pairOK t47 t64 &&
  pairOK t47 t65 &&
  pairOK t47 t66 &&
  pairOK t47 t67 &&
  pairOK t47 t68 &&
  pairOK t47 t69 &&
  pairOK t47 t70 &&
  pairOK t47 t71 &&
  pairOK t47 t72 &&
  pairOK t47 t73 &&
  pairOK t47 t74 &&
  pairOK t47 t75 &&
  pairOK t47 t76 &&
  pairOK t48 t49 &&
  pairOK t48 t50 &&
  pairOK t48 t51 &&
  pairOK t48 t52 &&
  pairOK t48 t53 &&
  pairOK t48 t54 &&
  pairOK t48 t55 &&
  pairOK t48 t56 &&
  pairOK t48 t57 &&
  pairOK t48 t58 &&
  pairOK t48 t59 &&
  pairOK t48 t60 &&
  pairOK t48 t61 &&
  pairOK t48 t62 &&
  pairOK t48 t63 &&
  pairOK t48 t64 &&
  pairOK t48 t65 &&
  pairOK t48 t66 &&
  pairOK t48 t67 &&
  pairOK t48 t68 &&
  pairOK t48 t69 &&
  pairOK t48 t70 &&
  pairOK t48 t71 &&
  pairOK t48 t72 &&
  pairOK t48 t73 &&
  pairOK t48 t74 &&
  pairOK t48 t75 &&
  pairOK t48 t76 &&
  pairOK t49 t50 &&
  pairOK t49 t51 &&
  pairOK t49 t52 &&
  pairOK t49 t53 &&
  pairOK t49 t54 &&
  pairOK t49 t55 &&
  pairOK t49 t56 &&
  pairOK t49 t57 &&
  pairOK t49 t58 &&
  pairOK t49 t59 &&
  pairOK t49 t60 &&
  pairOK t49 t61) = true
theorem q39 : Q39 := by unfold Q39; decide
def Q40 : Prop := (
  pairOK t49 t62 &&
  pairOK t49 t63 &&
  pairOK t49 t64 &&
  pairOK t49 t65 &&
  pairOK t49 t66 &&
  pairOK t49 t67 &&
  pairOK t49 t68 &&
  pairOK t49 t69 &&
  pairOK t49 t70 &&
  pairOK t49 t71 &&
  pairOK t49 t72 &&
  pairOK t49 t73 &&
  pairOK t49 t74 &&
  pairOK t49 t75 &&
  pairOK t49 t76 &&
  pairOK t50 t51 &&
  pairOK t50 t52 &&
  pairOK t50 t53 &&
  pairOK t50 t54 &&
  pairOK t50 t55 &&
  pairOK t50 t56 &&
  pairOK t50 t57 &&
  pairOK t50 t58 &&
  pairOK t50 t59 &&
  pairOK t50 t60 &&
  pairOK t50 t61 &&
  pairOK t50 t62 &&
  pairOK t50 t63 &&
  pairOK t50 t64 &&
  pairOK t50 t65 &&
  pairOK t50 t66 &&
  pairOK t50 t67 &&
  pairOK t50 t68 &&
  pairOK t50 t69 &&
  pairOK t50 t70 &&
  pairOK t50 t71 &&
  pairOK t50 t72 &&
  pairOK t50 t73 &&
  pairOK t50 t74 &&
  pairOK t50 t75 &&
  pairOK t50 t76 &&
  pairOK t51 t52 &&
  pairOK t51 t53 &&
  pairOK t51 t54 &&
  pairOK t51 t55 &&
  pairOK t51 t56 &&
  pairOK t51 t57 &&
  pairOK t51 t58 &&
  pairOK t51 t59 &&
  pairOK t51 t60 &&
  pairOK t51 t61 &&
  pairOK t51 t62 &&
  pairOK t51 t63 &&
  pairOK t51 t64 &&
  pairOK t51 t65 &&
  pairOK t51 t66 &&
  pairOK t51 t67 &&
  pairOK t51 t68 &&
  pairOK t51 t69 &&
  pairOK t51 t70 &&
  pairOK t51 t71 &&
  pairOK t51 t72 &&
  pairOK t51 t73 &&
  pairOK t51 t74) = true
theorem q40 : Q40 := by unfold Q40; decide
def Q41 : Prop := (
  pairOK t51 t75 &&
  pairOK t51 t76 &&
  pairOK t52 t53 &&
  pairOK t52 t54 &&
  pairOK t52 t55 &&
  pairOK t52 t56 &&
  pairOK t52 t57 &&
  pairOK t52 t58 &&
  pairOK t52 t59 &&
  pairOK t52 t60 &&
  pairOK t52 t61 &&
  pairOK t52 t62 &&
  pairOK t52 t63 &&
  pairOK t52 t64 &&
  pairOK t52 t65 &&
  pairOK t52 t66 &&
  pairOK t52 t67 &&
  pairOK t52 t68 &&
  pairOK t52 t69 &&
  pairOK t52 t70 &&
  pairOK t52 t71 &&
  pairOK t52 t72 &&
  pairOK t52 t73 &&
  pairOK t52 t74 &&
  pairOK t52 t75 &&
  pairOK t52 t76 &&
  pairOK t53 t54 &&
  pairOK t53 t55 &&
  pairOK t53 t56 &&
  pairOK t53 t57 &&
  pairOK t53 t58 &&
  pairOK t53 t59 &&
  pairOK t53 t60 &&
  pairOK t53 t61 &&
  pairOK t53 t62 &&
  pairOK t53 t63 &&
  pairOK t53 t64 &&
  pairOK t53 t65 &&
  pairOK t53 t66 &&
  pairOK t53 t67 &&
  pairOK t53 t68 &&
  pairOK t53 t69 &&
  pairOK t53 t70 &&
  pairOK t53 t71 &&
  pairOK t53 t72 &&
  pairOK t53 t73 &&
  pairOK t53 t74 &&
  pairOK t53 t75 &&
  pairOK t53 t76 &&
  pairOK t54 t55 &&
  pairOK t54 t56 &&
  pairOK t54 t57 &&
  pairOK t54 t58 &&
  pairOK t54 t59 &&
  pairOK t54 t60 &&
  pairOK t54 t61 &&
  pairOK t54 t62 &&
  pairOK t54 t63 &&
  pairOK t54 t64 &&
  pairOK t54 t65 &&
  pairOK t54 t66 &&
  pairOK t54 t67 &&
  pairOK t54 t68 &&
  pairOK t54 t69) = true
theorem q41 : Q41 := by unfold Q41; decide
def Q42 : Prop := (
  pairOK t54 t70 &&
  pairOK t54 t71 &&
  pairOK t54 t72 &&
  pairOK t54 t73 &&
  pairOK t54 t74 &&
  pairOK t54 t75 &&
  pairOK t54 t76 &&
  pairOK t55 t56 &&
  pairOK t55 t57 &&
  pairOK t55 t58 &&
  pairOK t55 t59 &&
  pairOK t55 t60 &&
  pairOK t55 t61 &&
  pairOK t55 t62 &&
  pairOK t55 t63 &&
  pairOK t55 t64 &&
  pairOK t55 t65 &&
  pairOK t55 t66 &&
  pairOK t55 t67 &&
  pairOK t55 t68 &&
  pairOK t55 t69 &&
  pairOK t55 t70 &&
  pairOK t55 t71 &&
  pairOK t55 t72 &&
  pairOK t55 t73 &&
  pairOK t55 t74 &&
  pairOK t55 t75 &&
  pairOK t55 t76 &&
  pairOK t56 t57 &&
  pairOK t56 t58 &&
  pairOK t56 t59 &&
  pairOK t56 t60 &&
  pairOK t56 t61 &&
  pairOK t56 t62 &&
  pairOK t56 t63 &&
  pairOK t56 t64 &&
  pairOK t56 t65 &&
  pairOK t56 t66 &&
  pairOK t56 t67 &&
  pairOK t56 t68 &&
  pairOK t56 t69 &&
  pairOK t56 t70 &&
  pairOK t56 t71 &&
  pairOK t56 t72 &&
  pairOK t56 t73 &&
  pairOK t56 t74 &&
  pairOK t56 t75 &&
  pairOK t56 t76 &&
  pairOK t57 t58 &&
  pairOK t57 t59 &&
  pairOK t57 t60 &&
  pairOK t57 t61 &&
  pairOK t57 t62 &&
  pairOK t57 t63 &&
  pairOK t57 t64 &&
  pairOK t57 t65 &&
  pairOK t57 t66 &&
  pairOK t57 t67 &&
  pairOK t57 t68 &&
  pairOK t57 t69 &&
  pairOK t57 t70 &&
  pairOK t57 t71 &&
  pairOK t57 t72 &&
  pairOK t57 t73) = true
theorem q42 : Q42 := by unfold Q42; decide
def Q43 : Prop := (
  pairOK t57 t74 &&
  pairOK t57 t75 &&
  pairOK t57 t76 &&
  pairOK t58 t59 &&
  pairOK t58 t60 &&
  pairOK t58 t61 &&
  pairOK t58 t62 &&
  pairOK t58 t63 &&
  pairOK t58 t64 &&
  pairOK t58 t65 &&
  pairOK t58 t66 &&
  pairOK t58 t67 &&
  pairOK t58 t68 &&
  pairOK t58 t69 &&
  pairOK t58 t70 &&
  pairOK t58 t71 &&
  pairOK t58 t72 &&
  pairOK t58 t73 &&
  pairOK t58 t74 &&
  pairOK t58 t75 &&
  pairOK t58 t76 &&
  pairOK t59 t60 &&
  pairOK t59 t61 &&
  pairOK t59 t62 &&
  pairOK t59 t63 &&
  pairOK t59 t64 &&
  pairOK t59 t65 &&
  pairOK t59 t66 &&
  pairOK t59 t67 &&
  pairOK t59 t68 &&
  pairOK t59 t69 &&
  pairOK t59 t70 &&
  pairOK t59 t71 &&
  pairOK t59 t72 &&
  pairOK t59 t73 &&
  pairOK t59 t74 &&
  pairOK t59 t75 &&
  pairOK t59 t76 &&
  pairOK t60 t61 &&
  pairOK t60 t62 &&
  pairOK t60 t63 &&
  pairOK t60 t64 &&
  pairOK t60 t65 &&
  pairOK t60 t66 &&
  pairOK t60 t67 &&
  pairOK t60 t68 &&
  pairOK t60 t69 &&
  pairOK t60 t70 &&
  pairOK t60 t71 &&
  pairOK t60 t72 &&
  pairOK t60 t73 &&
  pairOK t60 t74 &&
  pairOK t60 t75 &&
  pairOK t60 t76 &&
  pairOK t61 t62 &&
  pairOK t61 t63 &&
  pairOK t61 t64 &&
  pairOK t61 t65 &&
  pairOK t61 t66 &&
  pairOK t61 t67 &&
  pairOK t61 t68 &&
  pairOK t61 t69 &&
  pairOK t61 t70 &&
  pairOK t61 t71) = true
theorem q43 : Q43 := by unfold Q43; decide
def Q44 : Prop := (
  pairOK t61 t72 &&
  pairOK t61 t73 &&
  pairOK t61 t74 &&
  pairOK t61 t75 &&
  pairOK t61 t76 &&
  pairOK t62 t63 &&
  pairOK t62 t64 &&
  pairOK t62 t65 &&
  pairOK t62 t66 &&
  pairOK t62 t67 &&
  pairOK t62 t68 &&
  pairOK t62 t69 &&
  pairOK t62 t70 &&
  pairOK t62 t71 &&
  pairOK t62 t72 &&
  pairOK t62 t73 &&
  pairOK t62 t74 &&
  pairOK t62 t75 &&
  pairOK t62 t76 &&
  pairOK t63 t64 &&
  pairOK t63 t65 &&
  pairOK t63 t66 &&
  pairOK t63 t67 &&
  pairOK t63 t68 &&
  pairOK t63 t69 &&
  pairOK t63 t70 &&
  pairOK t63 t71 &&
  pairOK t63 t72 &&
  pairOK t63 t73 &&
  pairOK t63 t74 &&
  pairOK t63 t75 &&
  pairOK t63 t76 &&
  pairOK t64 t65 &&
  pairOK t64 t66 &&
  pairOK t64 t67 &&
  pairOK t64 t68 &&
  pairOK t64 t69 &&
  pairOK t64 t70 &&
  pairOK t64 t71 &&
  pairOK t64 t72 &&
  pairOK t64 t73 &&
  pairOK t64 t74 &&
  pairOK t64 t75 &&
  pairOK t64 t76 &&
  pairOK t65 t66 &&
  pairOK t65 t67 &&
  pairOK t65 t68 &&
  pairOK t65 t69 &&
  pairOK t65 t70 &&
  pairOK t65 t71 &&
  pairOK t65 t72 &&
  pairOK t65 t73 &&
  pairOK t65 t74 &&
  pairOK t65 t75 &&
  pairOK t65 t76 &&
  pairOK t66 t67 &&
  pairOK t66 t68 &&
  pairOK t66 t69 &&
  pairOK t66 t70 &&
  pairOK t66 t71 &&
  pairOK t66 t72 &&
  pairOK t66 t73 &&
  pairOK t66 t74 &&
  pairOK t66 t75) = true
theorem q44 : Q44 := by unfold Q44; decide
def Q45 : Prop := (
  pairOK t66 t76 &&
  pairOK t67 t68 &&
  pairOK t67 t69 &&
  pairOK t67 t70 &&
  pairOK t67 t71 &&
  pairOK t67 t72 &&
  pairOK t67 t73 &&
  pairOK t67 t74 &&
  pairOK t67 t75 &&
  pairOK t67 t76 &&
  pairOK t68 t69 &&
  pairOK t68 t70 &&
  pairOK t68 t71 &&
  pairOK t68 t72 &&
  pairOK t68 t73 &&
  pairOK t68 t74 &&
  pairOK t68 t75 &&
  pairOK t68 t76 &&
  pairOK t69 t70 &&
  pairOK t69 t71 &&
  pairOK t69 t72 &&
  pairOK t69 t73 &&
  pairOK t69 t74 &&
  pairOK t69 t75 &&
  pairOK t69 t76 &&
  pairOK t70 t71 &&
  pairOK t70 t72 &&
  pairOK t70 t73 &&
  pairOK t70 t74 &&
  pairOK t70 t75 &&
  pairOK t70 t76 &&
  pairOK t71 t72 &&
  pairOK t71 t73 &&
  pairOK t71 t74 &&
  pairOK t71 t75 &&
  pairOK t71 t76 &&
  pairOK t72 t73 &&
  pairOK t72 t74 &&
  pairOK t72 t75 &&
  pairOK t72 t76 &&
  pairOK t73 t74 &&
  pairOK t73 t75 &&
  pairOK t73 t76 &&
  pairOK t74 t75 &&
  pairOK t74 t76 &&
  pairOK t75 t76) = true
theorem q45 : Q45 := by unfold Q45; decide

/-- Los 77 sombreros tienen interiores disjuntos dos a dos. -/
def Disjuntos : Prop :=
  Selfs ∧ Q0 ∧ Q1 ∧ Q2 ∧ Q3 ∧ Q4 ∧ Q5 ∧ Q6 ∧ Q7 ∧ Q8 ∧ Q9 ∧ Q10 ∧ Q11 ∧ Q12 ∧ Q13 ∧ Q14 ∧ Q15 ∧ Q16 ∧ Q17 ∧ Q18 ∧ Q19 ∧ Q20 ∧ Q21 ∧ Q22 ∧ Q23 ∧ Q24 ∧ Q25 ∧ Q26 ∧ Q27 ∧ Q28 ∧ Q29 ∧ Q30 ∧ Q31 ∧ Q32 ∧ Q33 ∧ Q34 ∧ Q35 ∧ Q36 ∧ Q37 ∧ Q38 ∧ Q39 ∧ Q40 ∧ Q41 ∧ Q42 ∧ Q43 ∧ Q44 ∧ Q45
theorem patch_disjoint_kernel : Disjuntos := by
  exact ⟨selfs, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45⟩

theorem puente : Mapeo ∧ Cero := ⟨mapeo, cero⟩

#print axioms HatP1.patch_disjoint_kernel
#print axioms HatP1.puente

end HatP1
