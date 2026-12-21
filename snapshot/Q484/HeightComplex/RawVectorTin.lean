import Q484.HeightFull.MarkedProjectionData
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
noncomputable section
variable {K L I : Type} [Field K] [Field L] [Algebra K L]
    {J : I → Type} {G B : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    (datum : MarkedProjectionData G B L J)
    {T : ∀ i, J i → Over (Spec (.of K))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (lT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (lT i j)]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K L))

def rawVectorKernel : AddSubgroup Src where
  carrier := {x | (∀ i, datum.base x i = 0) ∧ (∀ i j, mapFieldPoints (lT i j) x = 0)}
  zero_mem' := by
    constructor
    · intro i
      letI := datum.isMon i
      exact map_zero (mapFieldPoints (datum.baseMap i))
    · exact fun i j => map_zero _
  add_mem' := by
    intro x y hx hy
    constructor
    · intro i
      letI := datum.isMon i
      exact (map_add (mapFieldPoints (datum.baseMap i)) x y).trans
        ((congrArg₂ (· + ·) (hx.1 i) (hy.1 i)).trans (zero_add _))
    · intro i j
      rw [map_add,hx.2 i j,hy.2 i j,zero_add]
  neg_mem' := by
    intro x hx
    constructor
    · intro i
      letI := datum.isMon i
      exact (map_neg (mapFieldPoints (datum.baseMap i)) x).trans
        ((congrArg Neg.neg (hx.1 i)).trans neg_zero)
    · intro i j
      rw [map_neg,hx.2 i j,neg_zero]

theorem rawVectorTin [CharZero L] (e : datum.rawVectorKernel lT ≃+ (I → L))
    {N : ℕ} (hN : N ≠ 0) :
    ∀ x : Src, (∀ i, datum.base x i = 0) → (∀ i j, mapFieldPoints (lT i j) x = 0) →
      ∃! y : Src, (∀ i, datum.base y i = 0) ∧ (∀ i j, mapFieldPoints (lT i j) y = 0) ∧
        N • y = x := by
  intro x hx ht
  let a : datum.rawVectorKernel lT := ⟨x,hx,ht⟩
  let b := e.symm (fun i => e a i / (N : L))
  have hn : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hb : N • b = a := by
    apply e.injective
    rw [map_nsmul,show e b = _ from e.apply_symm_apply _]
    funext i
    change N • (e a i / (N:L)) = e a i
    rw [nsmul_eq_mul,mul_div_cancel₀ _ hn]
  refine ⟨b.val,⟨b.property.1,b.property.2,congrArg Subtype.val hb⟩,?_⟩
  rintro y ⟨hy,hty,hn'⟩
  let d : datum.rawVectorKernel lT := ⟨y,hy,hty⟩
  have hd : N • d = N • b := hb.symm ▸ (show N • d = a from Subtype.ext hn')
  have he := congrArg e hd
  rw [map_nsmul,map_nsmul] at he
  have eq : d = b := by
    apply e.injective
    funext i
    have hi := congrFun he i
    change N • e d i = N • e b i at hi
    rw [nsmul_eq_mul,nsmul_eq_mul] at hi
    exact mul_left_cancel₀ hn hi
  exact congrArg Subtype.val eq

#print axioms rawVectorTin
end
end Q484.Height.MarkedProjectionData
