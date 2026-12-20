import Q484.CrystalFull.ManyCurves

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hd : ∀ g p i j, ((d i).tate g p).val.det = ((d j).tate g p).val.det)

def fullFamilyTate (hd : ∀ g p i j, ((d i).tate g p).val.det = ((d j).tate g p).val.det) :
    (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, equalDet (Option σ) ℤ_[p.val]) where
  toFun g p := ⟨fun i => (d i).tate g p,hd g p⟩
  map_one' := by
    funext p
    apply Subtype.ext
    funext i
    exact congrFun (map_one (d i).tate) p
  map_mul' g h := by
    funext p
    apply Subtype.ext
    funext i
    exact congrFun (map_mul (d i).tate g h) p

theorem many_good_places_nonCM [Algebra.IsIntegral K L] [CompactSpace (L ≃ₐ[K] L)]
    (index : (fullFamilyTate d hd).range.FiniteIndex) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, GoodPlace d p := by
  have cont : Continuous (fullFamilyTate d hd) := by
    apply continuous_pi
    intro p
    apply continuous_induced_rng.mpr
    change Continuous (fun g => (fullFamilyTate d hd g p).val)
    apply continuous_pi
    intro i
    exact (continuous_apply p).comp (d i).tate_continuous
  have ho := compactFiniteIndexOpen (fullFamilyTate d hd) cont index
  filter_upwards [open_image_surjective (fullFamilyTate d hd) ho] with p hp
  intro s z
  obtain ⟨B,hB,hred⟩ := liftDetOne p.val (fiveShears z) (fiveShears_det z)
  let T := fun i : Option σ => if i = some s then B else (1 : (Frame ℤ_[p.val])ˣ)
  have ht (i : Option σ) : (T i).val.det = 1 := by
    unfold T
    split
    · exact hB
    · exact Matrix.det_one
  let u : equalDet (Option σ) ℤ_[p.val] := ⟨T,fun i j => (ht i).trans (ht j).symm⟩
  obtain ⟨g,hg⟩ := hp u
  change fullFamilyTate d hd g p = u at hg
  have he (i : Option σ) : (d i).tate g p = T i := congrFun (congrArg Subtype.val hg) i
  refine ⟨g,?_,fun i hi => ?_⟩
  · change (glReduction p.val ((d (some s)).tate g p)).val = fiveShears z
    rw [he]
    simpa [T] using hred
  · change glReduction p.val ((d i).tate g p) = 1
    rw [he]
    simp [T,hi]

end
end Q484.CrystalFull
