import Q484.HeightFull.PicIdealChartAdd

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine
open scoped Classical
local instance secantPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private theorem u13_secant_values (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (R B : bernardiFibre W p) (hr : R ≠ 0) (hb : B ≠ 0)
    (sep : bernardiActualX W p.val R ≠ bernardiActualX W p.val B) :
    let E := W.map (Int.castRingHom ℚ_[p.val])
    let X := bernardiActualX W p.val
    let Y := bernardiActualY W p.val
    let m := (Y R - Y B) / (X R - X B)
    R + B ≠ 0 ∧ X (R+B) = E.addX (X R) (X B) m ∧
      Y (R+B) = E.addY (X R) (X B) (Y R) m := by
  cases R with
  | zero => exact (hr rfl).elim
  | some x y h =>
    cases B with
    | zero => exact (hb rfl).elim
    | some a b k =>
      change x ≠ a at sep
      intro E X Y m
      rw [Point.add_of_X_ne sep]
      refine ⟨Point.some_ne_zero _,?_,?_⟩
      · simp only [X,Y,E,m,bernardiActualX,bernardiActualY,slope_of_X_ne sep]
      · simp only [X,Y,E,m,bernardiActualX,bernardiActualY,slope_of_X_ne sep]

theorem u13_secant_continuity (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (_hW : W.Δ ≠ 0) (P B : bernardiFibre W p) (hp : P ≠ 0) (hb : B ≠ 0)
    (sep : bernardiActualX W p.val P ≠ bernardiActualX W p.val B) :
    letI := rankProjectiveTopology W p
    ContinuousAt (fun R : bernardiFibre W p => R + B) P := by
  letI := rankProjectiveTopology W p
  let E := W.map (Int.castRingHom ℚ_[p.val])
  let X := bernardiActualX W p.val
  let Y := bernardiActualY W p.val
  let A := fun R : bernardiFibre W p => if R = 0 then (1 : ℚ_[p.val]) else Y R
  let Z := fun R : bernardiFibre W p => if R = 0 then (0 : ℚ_[p.val]) else 1
  have top : ‹TopologicalSpace (bernardiFibre W p)› = rankConeTopology X Z A :=
    picIdealConeSwap X A Z
  have nz (R : bernardiFibre W p) : Z R ≠ 0 ↔ R ≠ 0 := by
    by_cases h : R = 0 <;> simp [Z,h]
  obtain ⟨near,cx,cy⟩ := rankConeChart X Z A top P ((nz P).mpr hp)
  have cx' : ContinuousAt X P := by
    apply cx.congr
    filter_upwards [near] with R h
    simp [Z,(nz R).mp h]
  have cy' : ContinuousAt Y P := by
    apply cy.congr
    filter_upwards [near] with R h
    simp [A,Z,(nz R).mp h]
  let m := fun R => (Y R - Y B) / (X R - X B)
  have fixedValue (a : ℚ_[p.val]) : ContinuousAt (fun _ : bernardiFibre W p => a) P :=
    continuousAt_const
  have cm : ContinuousAt m P :=
    (cy'.sub (fixedValue (Y B))).div (cx'.sub (fixedValue (X B))) (sub_ne_zero.mpr sep)
  let s := fun R => E.addX (X R) (X B) (m R)
  let t := fun R => E.addY (X R) (X B) (Y R) (m R)
  have cs : ContinuousAt s P :=
    ((((cm.pow 2).add ((fixedValue E.a₁).mul cm)).sub (fixedValue E.a₂)).sub cx').sub (fixedValue (X B))
  have ct : ContinuousAt t P :=
    ((((cm.mul (cs.sub cx')).add cy').neg).sub ((fixedValue E.a₁).mul cs)).sub (fixedValue E.a₃)
  have law : ∀ᶠ R in 𝓝 P, Z (R+B) ≠ 0 ∧ X (R+B) / Z (R+B) = s R ∧
      A (R+B) / Z (R+B) = t R := by
    filter_upwards [near,cx'.eventually_ne sep] with R hr hsep
    obtain ⟨ns,hx,hy⟩ := u13_secant_values W p R B ((nz R).mp hr) hb hsep
    refine ⟨(nz _).mpr ns,?_,?_⟩
    · simpa only [Z,if_neg ns,div_one] using (show X (R+B) = s R from hx)
    · simpa only [A,Z,if_neg ns,div_one] using (show Y (R+B) = t R from hy)
  have center := law.self_of_nhds
  apply rankConeConverge X Z A top (P+B) center.1 (fun R => R+B)
  · exact law.mono fun _ h => h.1
  · rw [center.2.1]
    exact cs.tendsto.congr' (law.mono fun _ h => h.2.1.symm)
  · rw [center.2.2]
    exact ct.tendsto.congr' (law.mono fun _ h => h.2.2.symm)

#print axioms u13_secant_continuity
end Q484.Height
