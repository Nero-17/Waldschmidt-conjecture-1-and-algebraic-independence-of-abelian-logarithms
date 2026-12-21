import Q484.CrystalFull.ManyCurves
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.JointCrystal Q484.CrystalFull Filter
attribute [local instance] primeFact

theorem sourcePool {I : Type} [DecidableEq I] [Fintype I]
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    (pool : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(pool r), Fact p.val.Prime]
    (large : ∀ n : ℕ, ∀ᶠ r in atTop, ∀ p : ↥(pool r), n ≤ p.val)
    (good : ∀ᶠ p : Nat.Primes in cofinite, GoodPlace b p) :
    ∀ᶠ r in atTop, ∀ p : ↥(pool r), GoodPlace b ⟨p.val,Fact.out⟩ := by
  have fin : {p : Nat.Primes | ¬ GoodPlace b p}.Finite := good
  obtain ⟨n,hn⟩ := (fin.image (fun p => p.val)).bddAbove
  filter_upwards [large (n+1)] with r hr
  intro p
  by_contra h
  exact (Nat.not_le.mpr (hr p)) (hn (Set.mem_image_of_mem (fun p : Nat.Primes => p.val)
    (show (⟨p.val,Fact.out⟩ : Nat.Primes) ∈ {p | ¬ GoodPlace b p} from h)))

end Q484.Crystal.NeroFirstCopy
