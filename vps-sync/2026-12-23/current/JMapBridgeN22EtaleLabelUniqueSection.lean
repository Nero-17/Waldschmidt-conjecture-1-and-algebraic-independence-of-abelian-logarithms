import Q484.CrystalFull.JetModelEtaleTorsion
import Q484.CrystalFull.JetModelFive
import Mathlib.RingTheory.Unramified.Finite

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine
open Algebra.FormallyUnramified
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem n22UniqueEtaleSection {A B : Type} [CommRing A] [HenselianLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    (f : B →ₐ[A] ResidueField A) :
    ∃! s : B →ₐ[A] A, ∀ z, residue A (s z) = f z := by
  obtain ⟨s,hs⟩ := etale_lift f
  refine ⟨s,hs,?_⟩
  intro r hr
  let π := Algebra.ofId A (ResidueField A)
  have eq : π.comp r = π.comp s := by
    apply AlgHom.ext
    intro b
    exact (hr b).trans (hs b).symm
  have one : residue A (equalizerIdempotent r s) = 1 := by
    change π (equalizerIdempotent r s) = 1
    rw [map_equalizerIdempotent,eq,equalizerIdempotent_self]
  have unit : IsUnit (equalizerIdempotent r s) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [one]; exact one_ne_zero)
  apply AlgHom.ext
  intro b
  exact unit.mul_left_inj.mp (apply_mul_equalizerIdempotent r s b)

private theorem n22MarkedEndpoint {A B F : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Field F] [DecidableEq F]
    (W : WeierstrassCurve A) (N : ℕ) (X Y : B)
    (reps : ∀ (k : Type) [Field k] [DecidableEq k] [Algebra A k],
      ∃ e : (B →ₐ[A] k) ≃ {P : (W.map (algebraMap A k)).toAffine.Point // N • P = 0 ∧ P ≠ 0},
        ∀ f, f X = affineCoords _ (e f).val false ∧ f Y = affineCoords _ (e f).val true)
    (s : B →ₐ[A] A) (ι : A →+* F) (E : WeierstrassCurve F) (he : W.map ι = E) :
    ∃ P : E.toAffine.Point, N • P = 0 ∧ P ≠ 0 ∧
      ι (s X) = affineCoords _ P false ∧ ι (s Y) = affineCoords _ P true := by
  subst E
  letI := ι.toAlgebra
  obtain ⟨e,h⟩ := reps F
  let q := (Algebra.ofId A F).comp s
  exact ⟨(e q).val,(e q).property.1,(e q).property.2,h q⟩

/- N22tors 在 TeX 2581–2590 选定剩余非零标签后调用 n22EtaleLabelUniqueSection。
   O 是待构造的非分歧分裂扩域整数环。B、rank、X、Y、reps、e、xy 来自同一个
   JetModelEtaleTorsion 见证，回接时逐项取出。ev、es、center、target 由原两端
   求值提供。此处只给椭圆曲线标签，向量核提升、周期分数和坐标界留给主卡。 -/
theorem n22EtaleLabelUniqueSection {O F : Type} [CommRing O] [NormedField F] [DecidableEq F]
    [HenselianLocalRing (PowerSeries O)] [DecidableEq (ResidueField (PowerSeries O))]
    (p N : ℕ) [Fact p.Prime] [CharP (ResidueField (PowerSeries O)) p] (_prime : ¬ p ∣ N)
    (c d₀ : Fin 5 → O) (i : O →+* F) (u : F) (ev : PowerSeries O →+* F)
    (es : ∀ z, HasSum (fun n : ℕ => i (PowerSeries.coeff n z) * u^n) (ev z))
    (E₀ E : WeierstrassCurve F) :
    let A := PowerSeries O
    let W := (jetModelFive c d₀).map
      (Polynomial.aeval (PowerSeries.X : PowerSeries O) : Polynomial O →ₐ[O] PowerSeries O).toRingHom
    let atZero := i.comp PowerSeries.constantCoeff
    W.map atZero = E₀ → W.map ev = E →
    ∀ (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B],
    Module.finrank A B + 1 = N^2 →
    ∀ (X Y : B),
    (∀ (k : Type) [Field k] [DecidableEq k] [Algebra A k],
      ∃ e : (B →ₐ[A] k) ≃ {P : (W.map (algebraMap A k)).toAffine.Point // N • P = 0 ∧ P ≠ 0},
        ∀ f, f X = affineCoords _ (e f).val false ∧ f Y = affineCoords _ (e f).val true) →
    ∀ e : (B →ₐ[A] ResidueField A) ≃
        {P : (W.map (algebraMap A (ResidueField A))).toAffine.Point // N • P = 0 ∧ P ≠ 0},
    (∀ f, f X = affineCoords _ (e f).val false ∧ f Y = affineCoords _ (e f).val true) →
    ∀ (T : (W.map (algebraMap A (ResidueField A))).toAffine.Point)
      (ht : N • T = 0) (nt : T ≠ 0),
    let fT := e.symm ⟨T,ht,nt⟩
    (∃! s : B →ₐ[A] A, ∀ z, residue A (s z) = fT z) ∧
    ∃ s : B →ₐ[A] A, (∀ z, residue A (s z) = fT z) ∧
      let x := s X
      let y := s Y
      residue A x = affineCoords _ T false ∧ residue A y = affineCoords _ T true ∧
      ∃ (P : E₀.toAffine.Point) (Q : E.toAffine.Point),
        N • P = 0 ∧ P ≠ 0 ∧ N • Q = 0 ∧ Q ≠ 0 ∧
        atZero x = affineCoords _ P false ∧ atZero y = affineCoords _ P true ∧
        ev x = affineCoords _ Q false ∧ ev y = affineCoords _ Q true ∧
        HasSum (fun n => i (PowerSeries.coeff n x) * u^n) (affineCoords _ Q false) ∧
        HasSum (fun n => i (PowerSeries.coeff n y) * u^n) (affineCoords _ Q true) ∧
        ∀ r : B →ₐ[A] A, (∀ z, residue A (r z) = fT z) →
          r = s ∧ (∀ z, atZero (r z) = atZero (s z)) ∧ ∀ z, ev (r z) = ev (s z) := by
  intro A W atZero center target B _ _ _ _ rank X Y reps e xy T ht nt fT
  have unique := n22UniqueEtaleSection fT
  refine ⟨unique,?_⟩
  obtain ⟨s,hs,uniq⟩ := unique
  have lab : e fT = ⟨T,ht,nt⟩ := e.apply_symm_apply _
  obtain ⟨rx,ry⟩ := xy fT
  rw [lab] at rx ry
  obtain ⟨P,hp,np,xp,yp⟩ := n22MarkedEndpoint W N X Y reps s atZero E₀ center
  obtain ⟨Q,hq,nq,xq,yq⟩ := n22MarkedEndpoint W N X Y reps s ev E target
  refine ⟨s,hs,(hs X).trans rx,(hs Y).trans ry,P,Q,hp,np,hq,nq,xp,yp,xq,yq,?_,?_,?_⟩
  · rw [← xq]
    exact es (s X)
  · rw [← yq]
    exact es (s Y)
  · intro r hr
    have eq := uniq r hr
    subst r
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩

#print axioms n22UniqueEtaleSection
#print axioms n22EtaleLabelUniqueSection
end
end Q484.CrystalFull
