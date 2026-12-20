import Q484.Crystal.ExceptionNeroChartRepresentation
import Q484.Crystal.ExceptionNeroRationalUnique
import Q484.Crystal.ExceptionNeroSpecialN7Chart

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy

theorem dimClear23 {S D : Type} [Ring S] [Ring D] [Algebra ℚ D]
    (e : (S ⊗[ℤ] ℚ) ≃+ D) (i : S →+* D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (a : S →+ (Fin 4 → ℚ)) (ha : Function.Injective a) :
    Module.finrank ℚ D ≤ 4 := by
  obtain ⟨f,hf,_⟩ := rationalUnique a e i agree
  have hinj : Function.Injective f.toRatLinearMap := by
    apply (injective_iff_map_eq_zero f.toRatLinearMap).mpr
    intro d hd
    change f d = 0 at hd
    obtain ⟨n,hn,s,hs⟩ := integral_tensor_clear (e.symm d)
    have hi : i s = n • d := by rw [← agree, hs, map_nsmul, e.apply_symm_apply]
    have hz : s = 0 := by
      apply ha
      rw [← hf, hi, map_nsmul, hd, smul_zero, map_zero]
    have hz' : (n : ℚ) • d = 0 := by rw [Nat.cast_smul_eq_nsmul, ← hi, hz, map_zero]
    exact (smul_eq_zero.mp hz').resolve_left (Nat.cast_ne_zero.mpr hn)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem dimMilne23
    (pts : (T ⟶ A) ≃* Multiplicative V.Point)
    (realize : ∀ s : traceEndRing V, ∃! F : A ⟶ A, IsMonHom F ∧
      ∀ x : T ⟶ A, (pts (x ≫ F)).toAdd = s.val (pts x).toAdd)
    (coord : {f : A ⟶ A // IsMonHom f} → (Fin 4 → ℚ))
    (inj : Function.Injective coord)
    (add : ∀ (f g : A ⟶ A) (hf : IsMonHom f) (hg : IsMonHom g) (h : IsMonHom (f * g)),
      coord ⟨f * g,h⟩ = coord ⟨f,hf⟩ + coord ⟨g,hg⟩)
    {D : Type} [Ring D] [Algebra ℚ D]
    (e : (traceEndRing V ⊗[ℤ] ℚ) ≃+ D) (i : traceEndRing V →+* D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s) :
    Module.finrank ℚ D ≤ 4 := by
  obtain ⟨F,hF,act,_,_,plus⟩ := traceChartRepresentation V pts realize
  let a := fun s => coord ⟨F s,hF s⟩
  have hadd (s t : traceEndRing V) : a (s+t) = a s + a t := by
    have h : IsMonHom (F s * F t) := (plus s t) ▸ hF (s+t)
    have eq : (⟨F (s+t),hF (s+t)⟩ : {f : A ⟶ A // IsMonHom f}) = ⟨F s * F t,h⟩ :=
      Subtype.ext (plus s t)
    exact (congrArg coord eq).trans (add _ _ (hF s) (hF t) h)
  have hzero : a 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (a 0)).symm)
  let b : traceEndRing V →+ (Fin 4 → ℚ) :=
    { toFun := a, map_zero' := hzero, map_add' := hadd }
  apply dimClear23 e i agree b
  intro s t h
  change coord ⟨F s,hF s⟩ = coord ⟨F t,hF t⟩ at h
  have he : F s = F t := congrArg Subtype.val (inj h)
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro P
  obtain ⟨x,hx⟩ := pts.surjective (Multiplicative.ofAdd P)
  have hp : (pts x).toAdd = P := congrArg Multiplicative.toAdd hx
  rw [← hp, ← act, ← act, he]

#print axioms dimClear23
#print axioms dimMilne23
end Q484.Crystal.NeroFirstCopy
