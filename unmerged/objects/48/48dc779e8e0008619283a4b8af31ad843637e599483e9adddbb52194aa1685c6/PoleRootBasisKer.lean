import Q484.HeightComplex.PoleRootCenter
import Q484.HeightComplex.GridRootTorsion
namespace Q484.Height
open PointBiextension
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 2400000
theorem hpRootBasisKer (N : ℕ) [NeZero N] (D : PointBiextension A L) (P : PairIndex I → A)
    (φ : H →+ A) (basePt : I → U →+ H) (liftT : ∀ j, U →+ D.H (P j))
    (proj : ∀ j x, D.π (P j) (liftT j x) = φ (basePt j.val.1 x))
    (inj : ∀ x y, N • x = 0 → N • y = 0 → (∀ i, basePt i x = basePt i y) → (∀ j, liftT j x = liftT j y) → x = y)
    (sur : ∀ (a : I → H) (b : ∀ j, D.H (P j)), (∀ i, N • a i = 0) → (∀ j, N • b j = 0) → (∀ j, D.π (P j) (b j) = φ (a j.val.1)) →
      ∃ x, N • x = 0 ∧ (∀ i, basePt i x = a i) ∧ ∀ j, liftT j x = b j)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (V : D.Coordinates ι u Λ η)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (q : PairIndex I → A) (w z : PairIndex I → ℂ)
    (hq : ∀ j, N • q j = P j) (hw : ∀ j, ι (q j) = u (w j)) (hz : ∀ j, z j = N • w j) :
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
      (∀ r i, basePt i (basis.symm r).val = (β.symm (r.1 i)).val) ∧
      (∀ z : killedBy N U, (basis z).1 = 0 → ∀ j, liftT j z.val = D.j (P j) (root ((basis z).2 j)).val) ∧
      ∀ (r : TorsionCoords I N) (j : PairIndex I) (v : ℤ × ℤ),
        ((v.1 : ZMod N),(v.2 : ZMod N)) = r.1 j.val.1 →
        V.value (P j) (liftT j (basis.symm r).val) (Λ v / N) (z j) =
          Complex.exp (-(η v * w j) + ((r.2 j).val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  choose spl hs hj hv using fun j => gridRootSection V N (NeZero.pos N) (q j) (P j) (hq j) (w j) (hw j)
  obtain ⟨basis,row,col⟩ := gridRootTorsion N D P φ basePt liftT proj inj sur β root spl hs
  refine ⟨basis,row,?_,fun r j => hpRootCenter V basis β φ hβ root hroot j (P j) (w j) (z j)
    (hz j) (liftT j) (spl j) (hv j) (fun x => col x j) r⟩
  intro x hx j
  have e := col (basis x) j
  rw [basis.symm_apply_apply,hx,Pi.zero_apply,map_zero,map_zero] at e
  exact e.trans (hj j _)
#print axioms hpRootBasisKer
end Q484.Height


