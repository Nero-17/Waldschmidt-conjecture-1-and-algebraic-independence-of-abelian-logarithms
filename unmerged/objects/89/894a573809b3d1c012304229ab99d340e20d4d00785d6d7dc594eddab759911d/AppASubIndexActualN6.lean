import Q484.Unnumbered.SubIndexMargin
import Q484.Unnumbered.AppALatticeJoinN6
namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Module Filter
open scoped Classical
local notation "J₉" => Fin 3 × Fin 3
theorem appASubBasisN6 {n : ℕ}
    (W : Submodule ℚ (J₉ → ℚ))
    (T : AddSubgroup (lattice W)) (v : Module.Basis (Fin n) ℤ T) :
    LinearIndependent ℂ (fun j => integralForm ℂ (fun i => (v j).val.val i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hj
  have hmul (r : ℤ) (u : ℂ) : f (u*r) = f u * r := by
    simpa [zsmul_eq_mul,mul_comm] using map_zsmul f r u
  have eq (k : J₉) : ∑ i, f (c i) * ((v i).val.val k : ℚ) = 0 := by
    have h : ∑ i, c i * ((v i).val.val k : ℂ) = 0 := by
      simpa [LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using
        LinearMap.congr_fun hc (Pi.single (k) 1)
    have hh := congrArg f h
    rw [map_sum,map_zero] at hh
    simp_rw [hmul] at hh
    exact hh
  let d : ℤ := ∏ i, ((f (c i)).den : ℤ)
  have hd : 0 < d := Finset.prod_pos fun i _ => by exact_mod_cast (f (c i)).den_pos
  have hdiv (i : Fin n) : ((f (c i)).den : ℤ) ∣ d :=
    Finset.dvd_prod_of_mem (fun k => ((f (c k)).den : ℤ)) (Finset.mem_univ i)
  choose t ht using hdiv
  let z : Fin n → ℤ := fun i => (f (c i)).num * t i
  have hz (i : Fin n) : (d : ℚ) * f (c i) = (z i : ℚ) := by
    simp only [z,ht i,Int.cast_mul,Int.cast_natCast]
    rw [show ((f (c i)).den : ℚ) * t i * f (c i) =
      f (c i) * (f (c i)).den * t i by ring,Rat.mul_den_eq_num]
  have he : ∑ i, z i • v i = 0 := by
    apply (show Function.Injective T.subtype from fun _ _ h => Subtype.ext h)
    rw [map_sum,map_zero]
    simp only [map_zsmul]
    apply Subtype.ext
    funext k
    apply Int.cast_injective (α := ℚ)
    have hcoord (i : Fin n) : (T.subtype (v i)).val k = (v i).val.val k := rfl
    simp only [hcoord, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_zero, ← hz, mul_assoc, ← Finset.mul_sum, eq, mul_zero]
  have h := hz j
  rw [hf,mul_one,Fintype.linearIndependent_iff.mp v.linearIndependent z he j,Int.cast_zero] at h
  exact hd.ne' (by exact_mod_cast h)

theorem appASubIndexActualN6 {n : ℕ} {G : Type} [AddCommGroup G]
    (W : Submodule ℚ (J₉ → ℚ))
    (b : Basis (Fin n) ℤ (lattice W)) (T : AddSubgroup (lattice W))
    (t : Basis (Fin n) ℤ T) (f : lattice W →+ G) (S : AddSubgroup G)
    (hs : (S ⊔ f.range).index = 1)
    (B : ℝ) (hB : 0 < B) (hb : ∀ i, ‖(t i).val.val‖ ≤ B) :
    (S ⊔ T.map f).index ≤ T.index ∧
    (T.index : ℝ) ≤ (Real.sqrt 9)^n * B^n ∧
    ∀ r : ℝ, r * B^n ≤ ((S ⊔ T.map f).index : ℝ) → r ≤ 3^9 := by
  refine subIndexMargin (κ := J₉) (by simp) b T t (lattice W).subtype
    (appASubBasisN6 W T t) f S hs B hB ?_
  intro i j
  change |((t i).val.val j : ℝ)| ≤ B
  simpa only [Int.norm_eq_abs] using (norm_le_pi_norm (t i).val.val j).trans (hb i)

#print axioms appASubIndexActualN6
end Q484.Tensor


