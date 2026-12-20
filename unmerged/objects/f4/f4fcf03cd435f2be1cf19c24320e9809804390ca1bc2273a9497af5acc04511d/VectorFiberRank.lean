import Q484.HeightFull.VectorCechNonzero
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (c : Fin E.degree → K) (d : Fin E.degree)

noncomputable def vectorFiberRank (T : Over (Spec (.of K))) :
    (Fin E.degree → Γ(T.left,⊤)) →+ (Fin E.degree → Γ(T.left,⊤)) where
  toFun v i := baseConstant T (c i / c d) * v d
  map_zero' := by funext i; exact mul_zero _
  map_add' x y := by funext i; exact mul_add _ _ _

theorem vectorFiberRankNat {T S : Over (Spec (.of K))} (f : S ⟶ T)
    (v : Fin E.degree → Γ(T.left,⊤)) :
    vectorFiberRank E c d S (fun i => f.left.appTop (v i)) =
      fun i => f.left.appTop (vectorFiberRank E c d T v i) := by
  funext i
  change baseConstant S (c i / c d) * f.left.appTop (v d) = f.left.appTop (baseConstant T (c i / c d) * v d)
  rw [map_mul]
  have h : f.left.appTop (baseConstant T (c i / c d)) = baseConstant S (c i / c d) := by
    change (f.left ≫ T.hom).appTop _ = _
    rw [Over.w]
    rfl
  rw [h]

theorem vectorFiberRankFix (hd : c d ≠ 0) (T : Over (Spec (.of K)))
    (v : Fin E.degree → Γ(T.left,⊤)) (u : Γ(T.left,⊤))
    (hv : ∀ i, v i * u = baseConstant T (c i)) :
    vectorFiberRank E c d T v = v := by
  let φ : K →+* Γ(T.left,⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom
  have hu : IsUnit u := isUnit_of_mul_isUnit_right ((hv d).symm ▸
    (show IsUnit (baseConstant T (c d)) from (isUnit_iff_ne_zero.mpr hd).map φ))
  funext i
  apply hu.mul_left_inj.mp
  change φ (c i / c d) * v d * u = v i * u
  rw [mul_assoc,hv,hv]
  change φ (c i / c d) * φ (c d) = φ (c i)
  rw [← map_mul,div_mul_cancel₀ _ hd]

theorem vectorFiberRankBound (univ : E.universal)
    (g : E.total ⟶ E.total) [IsMonHom g] (hg : g ≫ E.projection = E.projection)
    (act : ∀ T v, (E.kernel T v).toMul ≫ g = (E.kernel T (vectorFiberRank E c d T v)).toMul) :
    E.degree ≤ 1 := by
  have eq : g = 𝟙 E.total := by
    apply (univ E).unique
    · exact ⟨hg,fun T x y => MonObj.mul_comp x.toMul y.toMul g⟩
    · refine ⟨Category.id_comp _,?_⟩
      intro T x y
      simp only [Category.comp_id]; rfl
  by_contra! hn
  haveI : Nontrivial (Fin E.degree) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i,hi⟩ := exists_ne d
  let T := fieldSource K
  let v : Fin E.degree → Γ(T.left,⊤) := fun j => if j = i then (Scheme.ΓSpecIso (.of K)).inv 1 else 0
  have h := act T v
  rw [eq,Category.comp_id] at h
  have hv := congrFun (E.faithful T (Additive.toMul.injective h)) i
  change v i = baseConstant T (c i / c d) * v d at hv
  simp only [v,if_pos rfl,if_neg hi.symm,mul_zero] at hv
  have hh := congrArg (fun a => (Scheme.ΓSpecIso (.of K)).hom a) hv
  simpa using hh

#print axioms vectorFiberRankBound
#print axioms vectorFiberRankFix
end Q484.HeightFull
