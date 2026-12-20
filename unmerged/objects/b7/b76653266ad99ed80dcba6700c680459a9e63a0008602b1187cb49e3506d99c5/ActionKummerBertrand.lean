import Q484.HeightFull.FiniteKummerEnd
import Q484.Geometry.Detector
import Q484.JointCrystal.CurveKummerCompact

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open WeierstrassCurve.Affine Q484.Geometry Q484.JointCrystal

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]

theorem marked_multiple_full {E : Type} [AddCommGroup E] (B : AbelianVariety K)
    (b : B.pointsOver L ≃+ E) (x : I → B.pointsOver L)
    (ind : markedEndIndependent B x)
    (H : AddSubgroup (I → E))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => b (x i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : E => n • z))
    (maps : AddSubgroup ((I → E) →+ E))
    (proj : ∀ i, detectorProjection i ∈ maps)
    (rows : ∀ f ∈ maps, ∀ i, ∃ u : B.variety ⟶ B.variety,
      ∀ y : B.pointsOver L, (b.symm (f (Pi.single i (b y)))).toMul = y.toMul ≫ u)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → E)) (n : ℕ)
      (u : (I → E) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (c : D), u ((a : I → E) + (c : I → E)) = n • (a,c)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps) : H = ⊤ := by
  by_contra hp
  obtain ⟨D,n,u,hn,hu,hm⟩ := complement hp
  have split := quasiProjection_of_complement H D maps
    (Set.range (fun i : I => (detectorProjection i).comp H.subtype))
    (fun i => ⟨i,rfl⟩) n hn u hu (by rintro _ ⟨i,rfl⟩; exact hm i)
  obtain ⟨f,hf,hne,hkill⟩ := detector_of_quasiProjection H maps proj div (fun _ => split) hp
  obtain ⟨m,hmpos,hx⟩ := multiple
  let g := m • f
  have hg := maps.nsmul_mem hf m
  let single : I → E →+ (I → E) := fun i =>
    { toFun := fun y => Pi.single i y
      map_zero' := by simp
      map_add' := fun y z => by ext k; by_cases h : k = i <;> simp [h] }
  let d := fun i => b.symm.toAddMonoidHom.comp
    (g.comp ((single i).comp b.toAddMonoidHom))
  have sum (v : I → B.pointsOver L) : ∑ i, d i (v i) = b.symm (g (fun i => b (v i))) := by
    change ∑ i, b.symm (g (Pi.single i (b (v i)))) = _
    rw [← map_sum,← map_sum]
    have h : ∑ i, Pi.single i (b (v i)) = (fun i => b (v i)) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [h]
  have hzero : ∀ i, d i = 0 := by
    apply ind d (rows g hg)
    rw [sum]
    have h : g (fun i => b (x i)) = 0 := by
      change m • f (fun i => b (x i)) = 0
      rw [← map_nsmul]
      exact hkill _ hx
    rw [h,map_zero]
  apply hne
  apply AddMonoidHom.ext
  intro y
  choose z hz using fun i => div m hmpos (y i)
  have h : b.symm (g z) = 0 := by
    simpa only [b.apply_symm_apply,hzero,AddMonoidHom.zero_apply,Finset.sum_const_zero]
      using (sum (fun i => b.symm (z i))).symm
  have hy : y = m • z := funext fun i => (hz i).symm
  rw [hy,map_nsmul]
  exact b.symm.injective (h.trans b.symm.map_zero.symm)

#print axioms marked_multiple_full
end Q484.Height
