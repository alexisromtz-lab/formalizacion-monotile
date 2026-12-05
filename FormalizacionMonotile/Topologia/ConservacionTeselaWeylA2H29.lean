import FormalizacionMonotile.Topologia.WeylCasimirA2H28

/-!
# ConservacionTeselaWeylA2H29: leyes por tesela, doble conteo y Kostant-Weyl

H28 acoplo la energia de paso a los pesos dominantes de `A2`.  H29 sube a la
tesela y cierra tres piezas:

* **Ley universal.**  En las 331 caras `n1 = n2 = 3`, `a + 2b = 8`,
  `E_Q + 2L = 54`, `E_Q + 2Phi = 36`, `L + b = 14`, `Phi + b = 5`; con
  `n1 = n2 = 3` las cinco son consecuencia de `a + 2b = 8`.
* **Doble conteo.**  Cada arista interior pertenece a dos caras y cada
  arista de frontera a una: `sum_C w = 2 w(int) + w(frontera)`.  Los
  ciclos no heredan las constantes `54`/`36`, que son leyes de cara.
* **Kostant y caracteres.**  `K(p,q) = min(p,q)+1` y la multiplicidad por
  la suma alternada de Weyl.  `diag(1,omega,omega^2)` no es central: el
  caracter de Weyl vale `1` en `1,10,10b`, `-1` en `8` y `0` en el resto;
  el central verdadero es `chi(omega I) = omega^((a-b) mod 3) dim`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace ConservacionTeselaWeylA2H29

set_option maxRecDepth 100000

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25 MordellDualidadA2H26 ChevalleyVerlindeA2H27 WeylCasimirA2H28

/-! ## 1. Ley universal por tesela -/

/-- **Ley universal**: `n1 = n2 = 3` y `a + 2b = 8` implican las cinco
constantes de cara. -/
theorem tesela_conservacion_universal (a b n1 n2 : Int)
    (h3 : n1 = 3) (h12 : n1 = n2) (h8 : a + 2 * b = 8) :
    a + 4 * b + 3 * (n1 + n2) + 2 * (a + b + n1 + n2) = 54 ∧
    a + 4 * b + 3 * (n1 + n2) + 2 * ((a + b) - n2) = 36 ∧
    (a + b + n1 + n2) + b = 14 ∧
    ((a + b) - n2) + b = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- La energia de paso queda fijada: `E_Q = a + 4b + 18 = 26 + 2b`. -/
theorem tesela_energia_universal (a b : Int) (h8 : a + 2 * b = 8) :
    a + 4 * b + 3 * (3 + 3) = 26 + 2 * b := by omega

/-- La carga `a` es par (lo fuerza `a + 2b = 8`). -/
theorem tesela_paridad (a b : Int) (h8 : a + 2 * b = 8) : a % 2 = 0 := by
  omega

/-! ## 2. Las dos clases de cara -/

/-- Clase dominante `(L,a,b,n1,n2,Phi,E_Q) = (13,6,1,3,3,4,28)`. -/
theorem cara_clase_uno_h29 :
    (6:Int) + 2 * 1 = 8 ∧ (28:Int) + 2 * 13 = 54 ∧
    (28:Int) + 2 * 4 = 36 ∧ (13:Int) + 1 = 14 ∧ (4:Int) + 1 = 5 := by
  decide

/-- Clase secundaria `(L,a,b,n1,n2,Phi,E_Q) = (14,8,0,3,3,5,26)`. -/
theorem cara_clase_dos_h29 :
    (8:Int) + 2 * 0 = 8 ∧ (26:Int) + 2 * 14 = 54 ∧
    (26:Int) + 2 * 5 = 36 ∧ (14:Int) + 0 = 14 ∧ (5:Int) + 0 = 5 := by
  decide

/-! ## 3. Doble conteo en los cuatro layouts -/

/-- H14 reparte `(a+2b, L, E_Q+2L) = (616, 1039, 4158)`. -/
theorem h14_doble :
    (616:Int) = 2 * 250 + 116 ∧ (1039:Int) = 2 * 436 + 167 ∧
    (4158:Int) = 2 * 1725 + 708 := by decide

theorem h15_doble :
    (616:Int) = 2 * 248 + 120 ∧ (1038:Int) = 2 * 432 + 174 ∧
    (4158:Int) = 2 * 1709 + 740 := by decide

theorem limpio_doble :
    (608:Int) = 2 * 247 + 114 ∧ (1025:Int) = 2 * 431 + 163 ∧
    (4104:Int) = 2 * 1706 + 692 := by decide

theorem corona_doble :
    (808:Int) = 2 * 250 + 308 ∧ (1351:Int) = 2 * 460 + 431 ∧
    (5454:Int) = 2 * 1845 + 1764 := by decide

/-! ## 4. Censos globales por cara -/

theorem total_ab :
    (538:Int) + 536 + 530 + 682 = 2286 ∧
    (39:Int) + 40 + 39 + 63 = 181 := by decide
theorem total_lphi :
    (1039:Int) + 1038 + 1025 + 1351 = 4453 ∧
    (346:Int) + 345 + 341 + 442 = 1474 := by decide
theorem total_eq : (2080:Int) + 2082 + 2054 + 2752 = 8968 := by decide
theorem total_dosb : (616:Int) + 616 + 608 + 808 = 2648 := by decide

/-- `sumas(a+2b) = 8 * caras`. -/
theorem total_dosb_caras : (2648:Int) = 8 * 331 := by decide

/-- `sumas(E_Q+2L) = 54 * caras`. -/
theorem total_eql_caras :
    (4158:Int) + 4158 + 4104 + 5454 = 54 * 331 := by decide

/-- `sumas(E_Q+2Phi) = 36 * caras`. -/
theorem total_eqphi_caras :
    (2772:Int) + 2772 + 2736 + 3636 = 36 * 331 := by decide

theorem total_ciclos :
    (157:Int) + 174 + 163 + 421 + 10 + 10 = 935 ∧
    (110:Int) + 120 + 114 + 302 + 6 + 6 = 658 := by decide

/-! ## 5. Particion de Kostant de A2 -/

/-- Particion de Kostant: `K(p,q) = min(p,q)+1` en el cono positivo. -/
def kostant (p q : Int) : Int :=
  if p < 0 || q < 0 then 0 else min p q + 1

/-- **Kostant en el cono**: la definicion se reduce a `min+1`. -/
theorem kostant_particion_a2 (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    kostant p q = min p q + 1 := by
  have hp' : ¬ p < 0 := by omega
  have hq' : ¬ q < 0 := by omega
  have hb : (p < 0 || q < 0) = false := by simp [hp', hq']
  unfold kostant
  simp [hb]

/-- **Multiplicidad del adjunto**: `m(0,0) = K(1,1) = 2`. -/
theorem kostant_multiplicidad_adjunta : kostant 1 1 = 2 := by decide

/-- **Dimension del adjunto**: `6*1 + 2 = 8 = weylDim 1 1`. -/
theorem kostant_dim_adjunta : 6 * 1 + kostant 1 1 = weylDim 1 1 := by
  decide

/-! ## 6. Suma alternada de Weyl -/

/-- Las seis imagenes de Weyl de `(x,y)` en la base de Dynkin. -/
def img (w : Nat) (x y : Int) : Int × Int :=
  match w with
  | 0 => (x, y)
  | 1 => (-x, x + y)
  | 2 => (x + y, -y)
  | 3 => (-x - y, x)
  | 4 => (y, -x - y)
  | _ => (-y, -x)

/-- Signo de cada elemento de Weyl (`-1` para las tres reflexiones). -/
def signo (w : Nat) : Int :=
  if w = 1 || w = 2 || w = 5 then -1 else 1

/-- Suma alternada de Weyl para la multiplicidad `m_lambda(mu)`. -/
def mult (a b x y : Int) : Int :=
  (List.range 6).foldl (fun acc w =>
    let v := img w (a + 1) (b + 1)
    let p := v.1 - (x + 1)
    let q := v.2 - (y + 1)
    let r := 2 * p + q
    let s := p + 2 * q
    let k := if r % 3 = 0 && s % 3 = 0 then kostant (r / 3) (s / 3) else 0
    acc + signo w * k) 0

/-- **Peso cero del adjunto**: `m(0,0) = 2`. -/
theorem mult_adjunta_cero : mult 1 1 0 0 = 2 := by decide

theorem mult_adjunta_raiz : mult 1 1 1 1 = 1 := by decide

/-- Suma de multiplicidades en la caja `[-n,n]^2`. -/
def sumaMult (a b : Int) (n : Nat) : Int :=
  (List.range (2 * n + 1)).foldl (fun acc i =>
    (List.range (2 * n + 1)).foldl (fun acc j =>
      acc + mult a b (Int.ofNat i - Int.ofNat n)
                    (Int.ofNat j - Int.ofNat n)) acc) 0

/-- **`sumaMult` del adjunto**: `1 + 6*1 + 1 = 8`. -/
theorem mult_adjunta_suma : sumaMult 1 1 3 = 8 := by decide

/-! ## 7. Caracteres de `sl3` -/

/-- Producto exacto en `Z[omega]` con `omega^2 = -1 - omega`. -/
def zomegaMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- `omega^k` como par entero, `k mod 3` euclideo. -/
def omega (k : Int) : Int × Int :=
  match k % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

/-- **`omega^2 = -1 - omega`**: el anillo `Z[omega]` es `Z[x]/(x^2+x+1)`. -/
theorem omega_cuadrado : zomegaMul (omega 1) (omega 1) = omega 2 := by decide

/-- Caracter de Weyl en `x = diag(1,omega,omega^2)`:
`sum_mu m(mu) * omega^(mu.2)`, en la caja `[-n,n]^2`. -/
def carDiag (a b : Int) (n : Nat) : Int × Int :=
  (List.range (2 * n + 1)).foldl (fun acc i =>
    (List.range (2 * n + 1)).foldl (fun acc j =>
      let m := mult a b (Int.ofNat i - Int.ofNat n)
                        (Int.ofNat j - Int.ofNat n)
      let t := zomegaMul (m, 0) (omega (Int.ofNat j - Int.ofNat n))
      (acc.1 + t.1, acc.2 + t.2)) acc) (0, 0)

/-- **Trivial**: `chi_1(diag) = 1`. -/
theorem carDiag_trivial : carDiag 0 0 3 = (1, 0) := by decide

/-- **Adjunto**: `chi_8(diag) = -1`, como predice `Weyl`. -/
theorem carDiag_adjunta : carDiag 1 1 3 = (-1, 0) := by decide

/-- **Decuplete**: `chi_10(diag) = 1`. -/
theorem carDiag_diez : carDiag 3 0 3 = (1, 0) := by decide

/-- **Veintisiete**: `chi_27(diag) = 0`. -/
theorem carDiag_veintisiete : carDiag 2 2 4 = (0, 0) := by decide

/-- Caracter central: `chi_lambda(omega I) = omega^((a-b) mod 3) dim`. -/
def carCentral (a b : Int) : Int × Int :=
  zomegaMul (weylDim a b, 0) (omega (a - b))

/-- **`chi(omega I) = omega^triality * dim`** en los 15 dominantes. -/
theorem caracter_central_sl3 :
    dominantes.map (fun w => carCentral w.1 w.2) =
      [(1, 0), (0, 3), (-3, -3), (-6, -6), (0, 6), (8, 0), (10, 0),
       (10, 0), (0, 15), (-15, -15), (0, 15), (-15, -15), (-24, -24),
       (0, 24), (27, 0)] := by decide

#print axioms tesela_conservacion_universal
#print axioms cara_clase_uno_h29
#print axioms total_eqphi_caras
#print axioms kostant_particion_a2
#print axioms kostant_dim_adjunta
#print axioms mult_adjunta_cero
#print axioms carDiag_adjunta
#print axioms caracter_central_sl3

end ConservacionTeselaWeylA2H29
