import N23GeometricIdealDetect

namespace Q484.CrystalFull
open Module
open scoped Classical
set_option maxHeartbeats 2400000

variable {k B : Type*} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [FiniteDimensional k B]

private theorem n23IdemZero (x : B) (hx : IsIdempotentElem x)
    (hz : ∀ Q : B →ₐ[k] k, Q x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := n23GeometricIdealDetect (k := k) (⊥ : Ideal B) x (fun Q _ => hz Q)
  have h : x ^ n = 0 := Ideal.mem_bot.mp hn
  exact (hx.pow_succ_eq n).symm.trans (by rw [pow_succ,h,zero_mul])

private theorem n23ComponentQuotient (k : Type*) [Field k] [Algebra k B]
    (b : B) (hb : IsIdempotentElem b) (x y : B) :
    let I := (Ideal.span ({1-b} : Set B)).restrictScalars k
    I.mkQ x = I.mkQ y ↔ b*x = b*y := by
  intro I
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  change x-y ∈ Ideal.span ({1-b} : Set B) ↔ _
  rw [Ideal.mem_span_singleton,← sub_eq_zero,← mul_sub]
  constructor
  · rintro ⟨z,hz⟩
    rw [hz,← mul_assoc,hb.mul_one_sub_self,zero_mul]
  · intro h
    exact ⟨x-y,by rw [sub_mul,one_mul,h,sub_zero]⟩

private theorem n23TranslateDimension {G : Type*} [Fintype G] (b : B)
    (hb : IsIdempotentElem b) (σ : G → B ≃ₐ[k] B)
    (orth : ∀ i j, i ≠ j → σ i b * σ j b = 0)
    (total : ∑ i, σ i b = 1) :
    finrank k B = Fintype.card G *
      finrank k (B ⧸ ((Ideal.span ({1-b} : Set B)).restrictScalars k)) := by
  let I := (Ideal.span ({1-b} : Set B)).restrictScalars k
  let f : B →ₗ[k] (G → B ⧸ I) :=
    LinearMap.pi fun i => I.mkQ.comp (σ i).symm.toLinearEquiv.toLinearMap
  have test (i : G) (x y : B) :
      f x i = f y i ↔ σ i b * x = σ i b * y := by
    change I.mkQ ((σ i).symm x) = I.mkQ ((σ i).symm y) ↔ _
    have eq : I.mkQ ((σ i).symm x) = I.mkQ ((σ i).symm y) ↔
        b * (σ i).symm x = b * (σ i).symm y :=
      n23ComponentQuotient k b hb _ _
    have mapped : σ i (b * (σ i).symm x) = σ i (b * (σ i).symm y) ↔
        b * (σ i).symm x = b * (σ i).symm y := (σ i).injective.eq_iff
    rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply] at mapped
    exact eq.trans mapped.symm
  have inj : Function.Injective f := by
    intro x y h
    have e : ∑ i, σ i b * x = ∑ i, σ i b * y := Finset.sum_congr rfl
      (fun i _ => (test i x y).mp (congrFun h i))
    rw [← Finset.sum_mul,← Finset.sum_mul,total,one_mul,one_mul] at e
    exact e
  have surj : Function.Surjective f := by
    intro z
    choose y hy using fun i => I.mkQ_surjective (z i)
    refine ⟨∑ i, σ i b * σ i (y i),?_⟩
    funext i
    have hi : f (σ i (y i)) i = z i := by
      change I.mkQ ((σ i).symm (σ i (y i))) = z i
      rw [AlgEquiv.symm_apply_apply,hy]
    refine Eq.trans ((test i _ (σ i (y i))).mpr ?_) hi
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [← mul_assoc,(hb.map (σ i)).eq]
    · intro j _ hji
      rw [← mul_assoc,orth i j (Ne.symm hji),zero_mul]
    · simp
  have dim := (LinearEquiv.ofBijective f ⟨inj,surj⟩).finrank_eq
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] using dim

theorem n23ComponentTranslationRank [Fintype (B →ₐ[k] k)] (P : B →ₐ[k] k)
    (a : ℕ) (card : Fintype.card (B →ₐ[k] k) = 2^a)
    (dim : finrank k B = (2^a)^2)
    (b : B) (hb : IsIdempotentElem b)
    (value : ∀ Q : B →ₐ[k] k, Q b = if Q = P then 1 else 0)
    (move : ∀ Q : B →ₐ[k] k, ∃ σ : B ≃ₐ[k] B, Q.comp σ.toAlgHom = P) :
    finrank k (B ⧸ ((Ideal.span ({1-b} : Set B)).restrictScalars k)) = 2^a := by
  choose σ hσ using move
  let e := fun Q => σ Q b
  have idem (Q) : IsIdempotentElem (e Q) := hb.map (σ Q)
  have ev (R Q : B →ₐ[k] k) : R (e Q) = if R = Q then 1 else 0 := by
    have eqP : R.comp (σ Q).toAlgHom = P ↔ R = Q := by
      constructor
      · intro h
        apply AlgHom.ext
        intro x
        obtain ⟨y,rfl⟩ := (σ Q).surjective x
        exact DFunLike.congr_fun (h.trans (hσ Q).symm) y
      · rintro rfl
        exact hσ _
    change (R.comp (σ Q).toAlgHom) b = _
    simp only [value,eqP]
  have orth (Q R : B →ₐ[k] k) (hne : Q ≠ R) : e Q * e R = 0 := by
    apply n23IdemZero (k := k) _ ((idem Q).mul (idem R))
    intro S
    rw [map_mul,ev,ev]
    by_cases h : S = Q
    · subst S
      simp [hne]
    · simp [h]
  have total : ∑ Q, e Q = 1 := by
    have hs : IsIdempotentElem (∑ Q, e Q) := by
      unfold IsIdempotentElem
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Finset.mul_sum,Finset.sum_eq_single Q]
      · exact (idem Q).eq
      · exact fun R _ h => orth Q R (Ne.symm h)
      · simp
    apply Eq.symm
    apply sub_eq_zero.mp
    apply n23IdemZero (k := k) _ hs.one_sub
    intro R
    simp [map_sum,ev]
  have rank := n23TranslateDimension b hb σ orth total
  rw [dim,card,pow_two (2^a)] at rank
  exact Nat.mul_left_cancel (by positivity : 0 < (2 : ℕ)^a) rank.symm

#print axioms n23ComponentTranslationRank
end Q484.CrystalFull
