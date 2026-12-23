import U13ActualShiftSigmaStrict
import U13ActualDenominatorValuation
import U13UnitPre043

namespace Q484.Height
open PowerSeries Q484.Signed
local instance u13MarkedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure U13MarkedAt {p : ℕ} [Fact p.Prime] (F : PowerSeries ℚ_[p])
    (d t q : ℚ_[p]) : Prop where
  nd : d ≠ 0
  nt : t ≠ 0
  nq : q ≠ 0
  ns : bernardiSum F q ≠ 0
  short : ‖t‖ < 1
  logStrict : ‖q - t‖ < ‖t‖
  series : SeriesValue q (bernardiSeries F) (bernardiSum F q)
  sigmaStrict : ‖bernardiSum F q - q‖ < ‖q‖
  vd : d.valuation = t.valuation
  vq : q.valuation = t.valuation
  vs : (bernardiSum F q).valuation = t.valuation
  unit : (bernardiSum F q / d).valuation = 0

private theorem u13MarkedRatio {p : ℕ} [Fact p.Prime] {F : PowerSeries ℚ_[p]}
    {a b c t u v x y z : ℚ_[p]}
    (P : U13MarkedAt F a t x) (Q : U13MarkedAt F b u y) (S : U13MarkedAt F c v z) :
    let σ := bernardiSum F
    let r := c * σ x * σ y / (a * b * σ z)
    r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1 := by
  intro σ r
  have hn : c * σ x * σ y ≠ 0 := mul_ne_zero (mul_ne_zero S.nd P.ns) Q.ns
  have hd : a * b * σ z ≠ 0 := mul_ne_zero (mul_ne_zero P.nd Q.nd) S.ns
  have nr : r ≠ 0 := div_ne_zero hn hd
  have vr : r.valuation = 0 := by
    unfold r σ
    rw [div_eq_mul_inv, Padic.valuation_mul hn (inv_ne_zero hd), Padic.valuation_inv,
      Padic.valuation_mul (mul_ne_zero S.nd P.ns) Q.ns, Padic.valuation_mul S.nd P.ns,
      Padic.valuation_mul (mul_ne_zero P.nd Q.nd) S.ns, Padic.valuation_mul P.nd Q.nd,
      S.vd, P.vs, Q.vs, P.vd, Q.vd, S.vs]
    abel
  exact ⟨nr,vr,by rw [Padic.norm_eq_zpow_neg_valuation nr,vr,neg_zero,zpow_zero]⟩

/-- A single projective neighbourhood works for the individual leading terms
and for the splitting ratio whenever all three rational points lie in it. -/
theorem u13_actual_marked_unit (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
    let σ := bernardiSum F
    let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
    let D := fun A => (den A : ℚ_[p.val])
    let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
      -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
    let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
    ∃ U : Set (bernardiFibre W p), IsOpen U ∧ 0 ∈ U ∧
      (∀ A : (W.map (Int.castRingHom ℚ)).Point, A ≠ 0 →
        bernardiActualPoint W p.val A ∈ U →
        bernardiY A ≠ 0 ∧ 0 < den A ∧ (bernardiX A).den = den A ^ 2 ∧
          U13MarkedAt F (D A) (t A) (q A)) ∧
      ∀ P Q : (W.map (Int.castRingHom ℚ)).Point,
        P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
        bernardiActualPoint W p.val P ∈ U →
        bernardiActualPoint W p.val Q ∈ U →
        bernardiActualPoint W p.val (P + Q) ∈ U →
        let r := D (P + Q) * σ (q P) * σ (q Q) / (D P * D Q * σ (q (P + Q)))
        r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1 := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
  let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  obtain ⟨V,oV,zV,strict⟩ := u13_actual_shift_sigma_strict W p hW d
  obtain ⟨B,oB,zB,base⟩ := u13_actual_denominator_valuation W p hW
  have point (A : (W.map (Int.castRingHom ℚ)).Point) (ha : A ≠ 0)
      (hA : bernardiActualPoint W p.val A ∈ V ∩ B) :
      bernardiY A ≠ 0 ∧ 0 < den A ∧ (bernardiX A).den = den A ^ 2 ∧
        U13MarkedAt F (D A) (t A) (q A) := by
    obtain ⟨ht,hq,_,series,hs,_⟩ := strict A ha hA.1
    obtain ⟨ny,short,_,_,_,pos,sq,_,_,u,eq,hu⟩ := base A ha hA.2
    obtain ⟨nd,nq,ns,vd,vq,vs,unit⟩ :=
      u13_unit_pre043 (fun _ => q A) σ (fun _ => D A) (t A) ht hq hs ⟨u,hu,eq⟩
    exact ⟨ny,pos,sq,⟨nd,ht,nq,ns,short,hq,series,hs,vd,vq,vs,unit⟩⟩
  refine ⟨V ∩ B,oV.inter oB,⟨zV,zB⟩,point,?_⟩
  intro P Q np nq ns hp hq hs
  exact u13MarkedRatio (point P np hp).2.2.2 (point Q nq hq).2.2.2
    (point (P + Q) ns hs).2.2.2

#print axioms u13_actual_marked_unit
end Q484.Height
