import JNativeHeightSource
import JNativeHeightGlue
import JNativeHeightPreimage
import JAAHeightPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))

noncomputable def resumeJointIso
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (ij : Fin n × Fin n) :
    (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme ≅
      Spec (.of (MvPolynomial
        ({u : Fin n // u ≠ ij.1} ⊕ {v : Fin n // v ≠ ij.2}) K)) := by
  change (jaaPairOpen p p (U K ij.1) (U K ij.2)).toScheme ≅ _
  refine (jaaPairIso p p (U K ij.1) (U K ij.2)).symm ≪≫ ?_
  rw [base ij.1, base ij.2]
  exact (nativeSourceIso K ij.1 ij.2).symm

noncomputable def resumeLocalMap
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (ij : Fin n × Fin n) :=
  (resumeJointIso K p base ij).hom ≫ chartSpec K ij.1 ij.2 ≫
    Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom) ≫
    (standardChartIso K ij).inv

theorem resumeClosedFromCharts
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (compat : ∀ i j, pullback.fst
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (resumeLocalMap K p base i ≫ (U K i).ι) =
      pullback.snd
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (resumeLocalMap K p base j ≫ (U K j).ι))
    (support : ∀ i j (x : ↥(jointPivotOpen (pullback.fst p p) (pullback.snd p p) i)),
      (resumeLocalMap K p base i ≫ (U K i).ι) x ∈ U K j →
      x.val ∈ jointPivotOpen (pullback.fst p p) (pullback.snd p p) j) :
    ∃ s : pullback p p ⟶ space (Fin n × Fin n) K, IsClosedImmersion s ∧
      ∀ i, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι ≫ s =
        resumeLocalMap K p base i ≫ (U K i).ι := by
  exact nativeClosedGlue K p (resumeJointIso K p base) (resumeLocalMap K p base)
    (fun _ => rfl) compat support

theorem resumeClosedFromProducts
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (compat : ∀ i j, pullback.fst
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (resumeLocalMap K p base i ≫ (U K i).ι) =
      pullback.snd
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (resumeLocalMap K p base j ≫ (U K j).ι))
    (hprod : ∀ q ij : Fin n × Fin n, ij ≠ q →
      ∀ y : (jointPivotOpen (pullback.fst p p) (pullback.snd p p) q).toScheme,
      ∃ u v : MvPolynomial ({i : Fin n // i ≠ q.1} ⊕ {j : Fin n // j ≠ q.2}) K,
        (((resumeJointIso K p base q).hom ≫ chartSpec K q.1 q.2 ≫
          Spec.map (CommRingCat.ofHom (jyChartEquiv K q).symm.toRingHom) ≫
          (standardChartIso K q).inv ≫ (U K q).ι) y ∈ U K ij ↔
          u * v ∉ ((resumeJointIso K p base q).hom y).asIdeal) ∧
        (pullback.fst p p y.1 ∈ U K ij.1 ↔ u ∉ ((resumeJointIso K p base q).hom y).asIdeal) ∧
        (pullback.snd p p y.1 ∈ U K ij.2 ↔ v ∉ ((resumeJointIso K p base q).hom y).asIdeal)) :
    ∃ s : pullback p p ⟶ space (Fin n × Fin n) K, IsClosedImmersion s ∧
      ∀ i, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι ≫ s =
        resumeLocalMap K p base i ≫ (U K i).ι := by
  obtain ⟨s, hs, _⟩ := jointPivotProjectiveGlue (pullback.fst p p) (pullback.snd p p)
    (resumeLocalMap K p base) compat
  refine ⟨s, nativeSegreFromLocalProducts K p (resumeJointIso K p base) s hprod ?_, hs⟩
  intro i
  simpa only [resumeLocalMap, Category.assoc] using hs i

end Q484.Projection.ProjectiveChart
