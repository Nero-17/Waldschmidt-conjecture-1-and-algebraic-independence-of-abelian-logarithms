import Q484.CrystalFull.ManyFixed
import Q484.CrystalFull.ManyCurves
import Q484.JointCrystal.CurvePurePair
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact weierstrassAction
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem many_double_orbit (p : Nat.Primes) (hp : GoodPlace d p) (s : σ)
    (A : Frame (ZMod p.val)) (ha : A.det = 1) :
    ∃ g : L ≃ₐ[K] L, ∀ t : Option σ, t ≠ some s →
      ∀ S T, curveDoublePure (E t) (E (some s)) p
        ((d t).basis p.val p.property.ne_zero)
        ((d (some s)).basis p.val p.property.ne_zero) g (S,T) = (S,A*T) := by
  obtain ⟨z,hz⟩ := fiveShears_surj A ha
  obtain ⟨g,hg,hf⟩ := hp s z
  refine ⟨g,fun t ht S T => ?_⟩
  change (pureBlock p.val ((d t).basis p.val p.property.ne_zero) g S,
    pureBlock p.val ((d (some s)).basis p.val p.property.ne_zero) g T) = _
  rw [(d t).finiteAction,(d (some s)).finiteAction,← reducedPair_matrix,
    ← reducedPair_matrix,hf t ht,hg,hz,Units.val_one,one_mul]

theorem many_double_orbit_level (p : Nat.Primes) (hp : GoodPlace d p) (s : σ)
    (A : Frame (ZMod p.val)) (ha : A.det = 1)
    {N : ℕ} (hn : N ≠ 0) (h : p.val ∣ N) :
    ∃ g : L ≃ₐ[K] L, ∀ t : Option σ, t ≠ some s →
      ∀ X : PureCopies (ZMod N),
      (doublePure N ((d t).basis N hn) ((d (some s)).basis N hn) g X).1.map
        (ZMod.castHom h (ZMod p.val)) = X.1.map (ZMod.castHom h (ZMod p.val)) ∧
      (doublePure N ((d t).basis N hn) ((d (some s)).basis N hn) g X).2.map
        (ZMod.castHom h (ZMod p.val)) = A * X.2.map (ZMod.castHom h (ZMod p.val)) := by
  obtain ⟨g,hg⟩ := many_double_orbit d p hp s A ha
  refine ⟨g,fun t ht X => ?_⟩
  have he := hg t ht (X.1.map (ZMod.castHom h (ZMod p.val)))
    (X.2.map (ZMod.castHom h (ZMod p.val)))
  simp only [doublePure_apply,
    pureBlock_reduce h _ _ ((d t).compatible hn p.property.ne_zero h),
    pureBlock_reduce h _ _ ((d (some s)).compatible hn p.property.ne_zero h)]
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end Q484.CrystalFull
