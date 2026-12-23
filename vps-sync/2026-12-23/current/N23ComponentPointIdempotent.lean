import N23GeometricIdealDetect

namespace Q484.CrystalFull
open scoped Classical

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] [FiniteDimensional k B]

/-- Separate the chosen point by a product over the other geometric points.
The empty product handles a fibre with only one geometric point. -/
private theorem n23PointIndicator (P : B →ₐ[k] k) :
    ∃ x : B, ∀ Q : B →ₐ[k] k, Q x = if Q = P then 1 else 0 := by
  let S := {Q : B →ₐ[k] k // Q ≠ P}
  letI := Fintype.ofFinite S
  have sep (q : S) : ∃ x : B, P x = 1 ∧ q.val x = 0 := by
    obtain ⟨y,hy⟩ := not_forall.mp (show ¬ ∀ y, P y = q.val y from
      fun h => q.property (DFunLike.ext _ _ h).symm)
    refine ⟨(y - algebraMap k B (q.val y)) * algebraMap k B (P y - q.val y)⁻¹,?_,?_⟩
    · rw [map_mul,map_sub,P.commutes,P.commutes]
      change (P y - q.val y) * (P y - q.val y)⁻¹ = 1
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hy)
    · rw [map_mul,map_sub,q.val.commutes]
      change (q.val y - q.val y) * q.val (algebraMap k B (P y - q.val y)⁻¹) = 0
      rw [sub_self,zero_mul]
  choose x hx hz using sep
  refine ⟨∏ q : S, x q,?_⟩
  intro Q
  rw [map_prod]
  by_cases eq : Q = P
  · subst Q
    rw [if_pos rfl]
    exact Finset.prod_eq_one fun q _ => hx q
  · rw [if_neg eq]
    let q : S := ⟨Q,eq⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (hz q)

/-- Nilpotents are allowed in the coordinate algebra. -/
theorem n23ComponentPointIdempotent [IsAlgClosed k] (P : B →ₐ[k] k) :
    ∃! b : B, b * b = b ∧ ∀ Q : B →ₐ[k] k, Q b = if Q = P then 1 else 0 := by
  let ev : B →+* ((B →ₐ[k] k) → k) := RingHom.pi fun Q => Q.toRingHom
  let δ : (B →ₐ[k] k) → k := fun Q => if Q = P then 1 else 0
  have nil : ∀ x ∈ RingHom.ker ev, IsNilpotent x := by
    intro x hx
    have zero := RingHom.mem_ker.mp hx
    obtain ⟨n,hn⟩ := n23GeometricIdealDetect (k := k) (⊥ : Ideal B) x
      (fun Q _ => congrFun zero Q)
    exact ⟨n,Ideal.mem_bot.mp hn⟩
  have mem : δ ∈ ev.range := by
    obtain ⟨x,hx⟩ := n23PointIndicator P
    exact ⟨x,funext hx⟩
  have idem : IsIdempotentElem δ := by
    change δ * δ = δ
    funext Q
    by_cases h : Q = P <;> simp [δ,h]
  obtain ⟨b,⟨hb,hval⟩,uniq⟩ :=
    existsUnique_isIdempotentElem_eq_of_ker_isNilpotent ev nil δ mem idem
  exact ⟨b,⟨hb,fun Q => congrFun hval Q⟩,fun x hx => uniq x ⟨hx.1,funext hx.2⟩⟩

theorem n23ComponentPointComplement [IsAlgClosed k] (P : B →ₐ[k] k) :
    ∃ b e : B, b * b = b ∧ (∀ Q : B →ₐ[k] k, Q b = if Q = P then 1 else 0) ∧
      e = 1 - b ∧ e * e = e ∧ P e = 0 ∧ b * e = 0 ∧ b + e = 1 := by
  obtain ⟨b,⟨hb,hval⟩,_⟩ := n23ComponentPointIdempotent P
  have idem : IsIdempotentElem b := hb
  refine ⟨b,1-b,hb,hval,rfl,idem.one_sub,?_,idem.mul_one_sub_self,?_⟩
  · rw [map_sub,map_one,hval P,if_pos rfl,sub_self]
  · rw [add_comm,sub_add_cancel]

#print axioms n23ComponentPointIdempotent
#print axioms n23ComponentPointComplement
end Q484.CrystalFull
