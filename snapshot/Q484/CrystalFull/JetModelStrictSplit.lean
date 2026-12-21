import Q484.CrystalFull.JetModelStrict

namespace Q484.CrystalFull
open IsLocalRing

variable {A B I : Type} [CommRing A] [CommRing B] [Algebra A B] [Finite I]

/-- A field-valued point of a finite product of copies of the base ring
is evaluation at a single index. This includes the empty product. -/
theorem jetModelStrictProjection {L : Type} [Field L] (j : A →+* L)
    (q : (I → A) →+* L) (base : ∀ a, q (fun _ => a) = j a) :
    ∃ i : I, ∀ b, q b = j (b i) := by
  classical
  letI := Fintype.ofFinite I
  let e : I → I → A := fun i k => if k = i then 1 else 0
  have he : ∑ i, e i = 1 := by
    funext k
    simp [Finset.sum_apply,e]
  have ex : ∃ i, q (e i) ≠ 0 := by
    by_contra! h
    have a := congrArg q he
    rw [map_sum,map_one,Finset.sum_eq_zero (fun i _ => h i)] at a
    exact zero_ne_one a
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,fun b => ?_⟩
  have eq : b * e i = (fun _ => b i) * e i := by
    funext k
    by_cases h : k = i <;> simp [e,h]
  apply mul_right_cancel₀ hi
  rw [← base,← map_mul,← map_mul,eq]

theorem jetModelStrictLift [IsLocalRing A] (s : B ≃ₐ[A] (I → A))
    (q : B →+* ResidueField A) (base : ∀ a, q (algebraMap A B a) = residue A a) :
    ∃ p : B →ₐ[A] A, ∀ b, residue A (p b) = q b := by
  have hb : ∀ a, (q.comp s.symm.toAlgHom.toRingHom) (fun _ => a) = residue A a := by
    intro a
    change q (s.symm (algebraMap A (I → A) a)) = _
    rw [s.symm.commutes,base]
  obtain ⟨i,hi⟩ := jetModelStrictProjection (residue A) _ hb
  let p : B →ₐ[A] A :=
    { toFun := fun b => s b i
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; simp
      map_mul' := by intros; simp
      commutes' := by intro a; rw [s.commutes]; rfl }
  refine ⟨p,fun b => ?_⟩
  have e := hi (s b)
  change q (s.symm (s b)) = residue A (p b) at e
  rw [s.symm_apply_apply] at e
  exact e.symm

end Q484.CrystalFull
