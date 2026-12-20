import Q484.HeightFull.VectorOpenPoint
import Q484.HeightFull.SigmaCurve
import Q484.HeightFull.SingleKernel

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra F ℂ]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

theorem actionFieldGeneric {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H ≃+ A) (π : T ⟶ C.variety) [IsMonHom π]
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (mark : H) (hm : φ mark = q)
    {S : ℂ → ℂ} (log : A → ℂ)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    (inc : schemeTorus K Unit ⟶ T)
    (hk : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (Uₐ : C.variety.left.Opens) (sT : vectorOpen C Uₐ ⟶ T) (hsT : sT ≫ π = vectorOpenMap C Uₐ)
    (sF : H → V) (hsF : ∀ a, p (sF a) = a)
    (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
      change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (lifts : ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
      ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
        u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul) :
    (∀ a c : A, a ∉ ({0,φ mark,-φ mark} : Set A) →
      c ∉ ({0,φ mark,-φ mark} : Set A) → a+c ∉ ({0,φ mark,-φ mark} : Set A) →
      ∀ u v w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
        φ (Additive.ofMul (u ≫ vectorOpenMap C Uₐ)) = a →
        φ (Additive.ofMul (v ≫ vectorOpenMap C Uₐ)) = c →
        φ (Additive.ofMul (w ≫ vectorOpenMap C Uₐ)) = a+c →
      ∃ m : Additive Fˣ, algebraMap F ℂ (m.toMul : F) =
        sigmaMultiply S (log a) (log c) (log q) ∧
        (Additive.ofMul (u ≫ sT) : V) + Additive.ofMul (v ≫ sT) =
          Additive.ofMul (w ≫ sT) + Additive.ofMul (unitPoint K F Unit (fun _ => m) ≫ inc)) := by
  have lift (a : A) (ha : a ∉ ({0,φ mark,-φ mark} : Set A)) :
      ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
        u ≫ vectorOpenMap C Uₐ = (φ.symm a).toMul ∧ u ≫ sT = (sF (φ.symm a)).toMul := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ha
    apply lifts
    · exact fun h => ha.1 (by rw [← φ.apply_symm_apply a,h,map_zero])
    · exact fun h => ha.2.1 (by rw [← φ.apply_symm_apply a,h])
    · exact fun h => ha.2.2 (by rw [← φ.apply_symm_apply a,h,map_neg])
  have eval (a : A) (ha : a ∉ ({0,φ mark,-φ mark} : Set A))
      (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ)
      (hu : φ (Additive.ofMul (u ≫ vectorOpenMap C Uₐ)) = a) :
      (Additive.ofMul (u ≫ sT) : V) = sF (φ.symm a) := by
    obtain ⟨v,hv,he⟩ := lift a ha
    have h : u ≫ vectorOpenMap C Uₐ = (φ.symm a).toMul :=
      congrArg Additive.toMul (φ.apply_eq_iff_eq_symm_apply.mp hu)
    have eq : u = v := by
      apply Over.OverMorphism.ext
      apply (cancel_mono Uₐ.ι).mp
      exact congrArg (fun g => g.left) (h.trans hv.symm)
    rw [eq]
    exact Additive.toMul.injective he
  intro a c ha hc hac u v w hu hv hw
  rw [eval a ha u hu,eval c hc v hv,eval _ hac w hw,map_add]
  refine ⟨D.μ a c q,realize _ _ _,?_⟩
  have h := hμ (φ.symm a) (φ.symm c)
  rw [φ.apply_symm_apply,φ.apply_symm_apply] at h
  have val := congrArg (fun z : p.ker => z.val) (κ.symm_apply_eq.mpr h.symm)
  have unit : (κ.symm (D.μ a c q)).val = Additive.ofMul (unitPoint K F Unit (fun _ => D.μ a c q) ≫ inc) :=
    Additive.toMul.injective (hk _)
  rw [← unit, val]
  change _ = sF (φ.symm a + φ.symm c) + (sF (φ.symm a) + sF (φ.symm c) - sF (φ.symm a + φ.symm c))
  abel

#print axioms actionFieldGeneric
end Q484.HeightFull

