import Q484.Unnumbered20.SubActualNext

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Module
local notation "Idx" => Fin 3 × Fin 3
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

private theorem u27BasisColumns {E G : Type} [AddCommGroup E] [AddCommGroup G]
    {n : ℕ} (T : AddSubgroup E) (t : Basis (Fin n) ℤ T) (f : E →+ G) :
    T.map f = AddSubgroup.closure (Set.range fun j => f (t j).val) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let u : T := ⟨x,hx⟩
    let g := f.comp T.subtype
    change g u ∈ AddSubgroup.closure (Set.range fun j => f (t j).val)
    rw [← t.sum_repr u, map_sum]
    apply AddSubgroup.sum_mem
    intro j _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    exact AddSubgroup.subset_closure ⟨j,rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact ⟨_,(t j).property,rfl⟩

theorem u27_actual_sublattice_ratio {n N : ℕ} [NeZero N]
    (W : Submodule ℚ (Idx → ℚ)) (b : Basis (Fin n) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin n) ℤ T)
    (S : AddSubgroup (Idx → ZMod N))
    (hs : (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index = 1)
    (B : ℝ) (hB : 0 < B) (hb : ∀ i, ‖(t i).val.val‖ ≤ B) :
    let f : lattice W →+ (Idx → ZMod N) :=
      (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
    let G := AddSubgroup.closure (Set.range fun j => f (t j).val)
    T.map f = G ∧ (S ⊔ G).index ≤ T.index ∧
    ((S ⊔ G).index : ℝ) / B^n ≤ (Real.sqrt 9)^n ∧
    (Real.sqrt 9)^n ≤ 3^9 ∧ ((S ⊔ G).index : ℝ) / B^n ≤ 3^9 := by
  intro f G
  have image : T.map f = G := u27BasisColumns T t f
  have full : f.range = (lattice W).toAddSubgroup.map (reduceIntegral N) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y.val,y.property,hy⟩
    · rintro ⟨y,hy,hxy⟩
      exact ⟨⟨y,hy⟩,hxy⟩
  have hi : (S ⊔ f.range).index = 1 := by rw [full,hs]
  obtain ⟨index,det,margin⟩ := appASubIndexActualN6 W b T t f S hi B hB hb
  rw [image] at index margin
  have ratio : ((S ⊔ G).index : ℝ) / B^n ≤ (Real.sqrt 9)^n :=
    (div_le_iff₀ (pow_pos hB n)).mpr
      ((show ((S ⊔ G).index : ℝ) ≤ T.index by exact_mod_cast index).trans det)
  obtain ⟨e,_⟩ := integralForm_column_basis (fun j => (t j).val.val) (appASubBasisN6 W T t)
  have dim : n ≤ 9 := by simpa using Fintype.card_le_of_embedding e
  refine ⟨image,index,ratio,?_,margin _ ?_⟩
  · rw [show Real.sqrt 9 = 3 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) dim
  · exact (div_mul_cancel₀ _ (pow_pos hB n).ne').le

#print axioms u27_actual_sublattice_ratio
end Q484.Tensor
