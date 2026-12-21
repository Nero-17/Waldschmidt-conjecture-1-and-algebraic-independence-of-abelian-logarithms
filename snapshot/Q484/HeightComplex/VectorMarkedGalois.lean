import Q484.HeightFull.VectorGridDescent
import Q484.HeightFull.MarkedDeletion

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A)

theorem vectorEvalGalois (V : E.total.left.Opens) (b : Γ(E.total.left,V))
    (g : F ≃ₐ[K] F) (y y' : E.ambientPoints F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ V)
    (hy' : y'.toMul.left (⊥ : PrimeSpectrum F) ∈ V)
    (eq : y' = changePoint E g.toAlgHom y) :
    g (ambientEval V y.toMul hy b) = ambientEval V y'.toMul hy' b := by
  subst y'
  exact change_eval g.toAlgHom V y.toMul hy hy' b

variable {R Z T : Type} [AddCommGroup T] [MulAction (F ≃ₐ[K] F) Z]
    [DistribMulAction (F ≃ₐ[K] F) T] {J : I → Type}
local notation "Idx" => I ⊕ (Bool × Fin 2)

theorem vectorMarkedGalois
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree)
    (base : Z → I → T) (mark : ∀ i, J i → T)
    (vec : R → Z → (Bool → Fin 2 → T) → Idx → F)
    (H : R → Z → (Bool → Fin 2 → T) → Idx → E.ambientPoints F)
    (hq : ∀ (g : F ≃ₐ[K] F) z i, g • base z i = base (g • z) i)
    (hd : ∀ (g : F ≃ₐ[K] F) i j, g • mark i j = mark i j)
    (hm : ∀ (g : F ≃ₐ[K] F) r z Y, Good (base z) mark → (∀ s i, Y s i ≠ 0) →
      ∀ i, H r (g • z) (fun s i => g • Y s i) i = changePoint E g.toAlgHom (H r z Y i))
    (hv : ∀ r z Y, Good (base z) mark → (∀ s i, Y s i ≠ 0) →
      ∀ i, ∃ hy : (E.project _ (H r z Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        vec r z Y i = vectorAt E (H r z Y i)
          (sectionValueAt E e s 2 (E.project _ (H r z Y i)) hy) k) :
    ∀ (g : F ≃ₐ[K] F) r z Y, Good (base z) mark → (∀ s i, Y s i ≠ 0) →
      ∀ i, g (vec r z Y i) = vec r (g • z) (fun s i => g • Y s i) i := by
  obtain ⟨b,hb⟩ := vectorSection E e s hs 2
  intro g r z Y good nz i
  let a := DistribMulAction.toAddEquiv T g
  have good' := (good_map (base z) (base (g • z)) mark a (hq g z) (hd g)).mp good
  have nz' : ∀ s j, g • Y s j ≠ 0 :=
    fun s j => (not_congr (map_eq_zero_iff a a.injective)).mpr (nz s j)
  obtain ⟨hy,hyb⟩ := hv r z Y good nz i
  obtain ⟨hy',hyb'⟩ := hv r (g • z) (fun s j => g • Y s j) good' nz' i
  rw [hyb,hyb',hb F _ hy k,hb F _ hy' k]
  exact vectorEvalGalois E _ (b k) g _ _ hy hy' (hm g r z Y good nz i)

#print axioms vectorEvalGalois
#print axioms vectorMarkedGalois
end Q484.HeightFull
