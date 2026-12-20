import Q484.HeightFull.RankAnalyticLift

namespace Q484.Height
open WeierstrassCurve.Affine
open scoped Classical

local instance rankStandardGroupPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem rankStandardTopologyNeg (W : WeierstrassCurve.Affine ℤ) (q : Nat.Primes)
    [T : TopologicalSpace (bernardiFibre W q)] (h : T = rankProjectiveTopology W q) :
    Continuous (fun A : bernardiFibre W q => -A) := by
  subst T
  letI : TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W q
  let E := W.map (Int.castRingHom ℚ_[q.val])
  let X := bernardiActualX W q.val
  let Y := fun A : bernardiFibre W q => if A = 0 then (1 : ℚ_[q.val]) else bernardiActualY W q.val A
  let Z := fun A : bernardiFibre W q => if A = 0 then (0 : ℚ_[q.val]) else 1
  let v := fun a : bernardiFibre W q × ℚ_[q.val]ˣ =>
    ((a.2 : ℚ_[q.val]) * X a.1, (a.2 : ℚ_[q.val]) * Y a.1, (a.2 : ℚ_[q.val]) * Z a.1)
  letI : TopologicalSpace (bernardiFibre W q × ℚ_[q.val]ˣ) := TopologicalSpace.induced v inferInstance
  have cv : Continuous v := continuous_induced_dom
  have cp : Continuous (Prod.fst : bernardiFibre W q × ℚ_[q.val]ˣ → bernardiFibre W q) :=
    continuous_coinduced_rng
  let f := fun a : bernardiFibre W q × ℚ_[q.val]ˣ =>
    (-a.1, if a.1 = 0 then -a.2 else a.2)
  have cf : Continuous f := by
    apply continuous_induced_rng.mpr
    have eq : v ∘ f = fun a =>
        ((v a).1, -(v a).2.1 - E.a₁ * (v a).1 - E.a₃ * (v a).2.2, (v a).2.2) := by
      funext a
      rcases a with ⟨A,t⟩
      cases A with
      | zero =>
        simp [v,f,X,Y,Z, show (Point.zero : bernardiFibre W q) = 0 from rfl,
          show bernardiActualX W q.val 0 = 0 from rfl]
      | some x y hxy =>
        have hn : Point.some x y hxy ≠ 0 := fun e => by cases e
        have hn' := neg_ne_zero.mpr hn
        simp only [Function.comp_apply, v, f, X, Y, Z, if_neg hn, if_neg hn']
        rw [Point.neg_some]
        simp only [bernardiActualX, bernardiActualY,negY,E]
        congr 2 <;> ring
    rw [eq]
    exact cv.fst.prodMk (((cv.snd.fst.neg.sub (continuous_const.mul cv.fst)).sub
      (continuous_const.mul cv.snd.snd)).prodMk cv.snd.snd)
  exact continuous_coinduced_dom.mpr (cp.comp cf)

theorem rankStandardTopologyGroup (W : WeierstrassCurve.Affine ℤ) (q : Nat.Primes)
    [T : TopologicalSpace (bernardiFibre W q)] (h : T = rankProjectiveTopology W q)
    (ha : Continuous (fun a : bernardiFibre W q × bernardiFibre W q => a.1 + a.2)) :
    IsTopologicalAddGroup (bernardiFibre W q) := by
  exact { continuous_add := ha, continuous_neg := rankStandardTopologyNeg W q h }

#print axioms rankStandardTopologyGroup
end Q484.Height
