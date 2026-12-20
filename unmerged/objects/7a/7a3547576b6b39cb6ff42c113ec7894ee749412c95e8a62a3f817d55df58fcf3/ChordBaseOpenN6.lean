import Q484.Unnumbered.ChordOpenN6
import Q484.Geometry.AdaptedParameters
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section
set_option maxHeartbeats 1400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem chordBaseValueN6 (A : Over (Spec (.of K))) (V : A.left.Opens) (a : K)
    (y : Spec (.of L) ⟶ A.left) (hy : y ≫ A.hom = fieldSpecMap K L)
    (hv : y (⊥ : PrimeSpectrum L) ∈ V) :
    sectionValue V (A.hom.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv a)) y hv =
      algebraMap K L a := by
  refine (sectionValue_pullLE A.hom ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv a) y hv).trans ?_
  simp only [hy]
  change (Scheme.ΓSpecIso (.of L)).hom ((fieldSpecMap K L).appLE ⊤ ⊤ le_rfl
    ((Scheme.ΓSpecIso (.of K)).inv a)) = _
  have happ : (fieldSpecMap K L).appLE ⊤ ⊤ le_rfl = (fieldSpecMap K L).appTop :=
    Scheme.Hom.appLE_eq_app (fieldSpecMap K L) (U := ⊤)
  rw [happ]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L)))
    ((Scheme.ΓSpecIso (.of K)).inv a)).trans
    (congrArg (algebraMap K L) (by exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id a))

theorem chordBaseOpenN6 (A : Over (Spec (.of K))) [IsIntegral A.left]
    (y : Spec (.of L) ⟶ A.left) (hy : y (⊥ : PrimeSpectrum L) = genericPoint A.left)
    (base : y ≫ A.hom = fieldSpecMap K L)
    (g : A.left ⟶ A.left) (U : A.left.Opens)
    (P : Fin 3 → K) (Q : Fin 3 → Γ(A.left,U))
    (hu : y (⊥ : PrimeSpectrum L) ∈ U) (ht : (y ≫ g) (⊥ : PrimeSpectrum L) ∈ U)
    (eq : chordCleared (fun i => algebraMap K L (P i))
      (fun i => sectionValue U (Q i) y hu)
      (fun i => sectionValue U (Q i) (y ≫ g) ht))
    (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ U)
    (hg : (x.left ≫ g) (⊥ : PrimeSpectrum K) ∈ U) :
    chordCleared P (fun i => sectionValue U (Q i) x.left hx)
      (fun i => sectionValue U (Q i) (x.left ≫ g) hg) := by
  let V := U ⊓ g ⁻¹ᵁ U
  have h : V ≤ g ⁻¹ᵁ U := inf_le_right
  have k : V ≤ U := inf_le_left
  let S := fun i => A.hom.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv (P i))
  let T := fun i => A.left.presheaf.map (homOfLE k).op (Q i)
  have hv : y (⊥ : PrimeSpectrum L) ∈ V := ⟨hu,ht⟩
  have hw : pointSupport A x ∈ V := ⟨hx,hg⟩
  have res {F : Type} [Field F] (z : Spec (.of F) ⟶ A.left)
      (hz : z (⊥ : PrimeSpectrum F) ∈ V) :
      (fun i => sectionValue V (T i) z hz) = fun i => sectionValue U (Q i) z (k hz) := by
    funext i
    have he : ⊤ ≤ z ⁻¹ᵁ V := by
      intro t _
      change z t ∈ V
      rw [Subsingleton.elim t (⊥ : PrimeSpectrum F)]
      exact hz
    exact congrArg (fun f : Γ(A.left,U) ⟶ Γ(Spec (.of F),⊤) =>
      (Scheme.ΓSpecIso (.of F)).hom (f (Q i))) (z.map_appLE he (homOfLE k).op)
  have ep : (fun i => sectionValue V (S i) y hv) = fun i => algebraMap K L (P i) :=
    funext fun i => chordBaseValueN6 A V (P i) y base hv
  have ex : (fun i => sectionValue V (S i) x.left hw) = P := by
    funext i
    have he : x.left ≫ A.hom = fieldSpecMap K K := by
      rw [Over.w]
      change 𝟙 _ = Spec.map _
      exact (Spec.map_id _).symm
    exact chordBaseValueN6 A V (P i) x.left he hw
  have a := chord_open y hy g U V h S T Q hv (by erw [ep, res y hv]; exact eq) x.left hw
  erw [ex, res x.left hw] at a
  exact a
#print axioms chordBaseOpenN6
end
end Q484.Unnumbered



