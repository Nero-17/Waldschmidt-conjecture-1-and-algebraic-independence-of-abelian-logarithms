import Q484.SignedFull.KatoHSquare23
import Q484.SignedFull.KatoTower22

namespace Q484.Signed

set_option maxHeartbeats 1800000 in
theorem katoLocal23 {G D Δ M : Type*} [Group G] [Group D] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M] [DistribMulAction D M]
    [TopologicalSpace G] [TopologicalSpace D] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (π : G →* Δ) (i : D →* G) (hi : Continuous i) (act : ∀ x (m : M), i x • m = x • m)
    (s : Δ → D) (hs : ∀ x, π (i (s x)) = x)
    (r : katoHOne22 G M →+ katoHOne22 π.ker M)
    (c : katoHOne22 π.ker M →+ katoHOne22 G M)
    (R : katoHOne22 D M →+ katoHOne22 (π.comp i).ker M)
    (C : katoHOne22 (π.comp i).ker M →+ katoHOne22 D M)
    (hr : ∀ a (f : G → M), a.val = QuotientAddGroup.mk f →
      (r a).val = QuotientAddGroup.mk (fun n : π.ker => f n))
    (hc : ∀ a (f : π.ker → M), a.val = QuotientAddGroup.mk f →
      (c a).val = QuotientAddGroup.mk (katoTransfer22 π (fun x => i (s x)) hs f))
    (hR : ∀ a (f : D → M), a.val = QuotientAddGroup.mk f →
      (R a).val = QuotientAddGroup.mk (fun n : (π.comp i).ker => f n))
    (hC : ∀ a (f : (π.comp i).ker → M), a.val = QuotientAddGroup.mk f →
      (C a).val = QuotientAddGroup.mk (katoTransfer22 (π.comp i) s hs f)) :
    ∃ (l : katoHOne22 G M →+ katoHOne22 D M)
      (L : katoHOne22 π.ker M →+ katoHOne22 (π.comp i).ker M),
      (∀ a (f : G → M), a.val = QuotientAddGroup.mk f →
        (l a).val = QuotientAddGroup.mk (fun x => f (i x))) ∧
      (∀ a (f : π.ker → M), a.val = QuotientAddGroup.mk f →
        (L a).val = QuotientAddGroup.mk (fun x : (π.comp i).ker => f ⟨i x,x.property⟩)) ∧
      (∀ a, L (r a) = R (l a)) ∧ ∀ b, l (c b) = C (L b) := by
  let j : (π.comp i).ker →* π.ker :=
    { toFun := fun x => ⟨i x,x.property⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i (x : D) (y : D)) }
  have hj : Continuous j := (hi.comp continuous_subtype_val).subtype_mk _
  obtain ⟨l,hl⟩ := katoPull23 i hi act
  obtain ⟨L,hL⟩ := katoPull23 (M := M) j hj (fun x m => act x m)
  refine ⟨l,L,hl,hL,?_,?_⟩
  · intro a
    obtain ⟨f,_,he⟩ := a.property
    apply Subtype.ext
    rw [hL _ _ (hr a f he.symm), hR _ _ (hl a f he.symm)]
    rfl
  · intro b
    obtain ⟨f,_,he⟩ := b.property
    apply Subtype.ext
    rw [hl _ _ (hc b f he.symm), hC _ _ (hL b f he.symm)]
    congr 1
    funext g
    unfold katoTransfer22
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [act]
    have e : katoShift22 π (fun x => i (s x)) hs (i g) x =
        j (katoShift22 (π.comp i) s hs g x) := by
      apply Subtype.ext
      simp only [j, katoShift22, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.comp_apply, map_mul, map_inv]
    rw [e]
    rfl

theorem katoLocalTower23 {A B C D : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    {α : ∀ n, A (n+1) →+ A n} {β : ∀ n, B (n+1) →+ B n}
    {γ : ∀ n, C (n+1) →+ C n} {δ : ∀ n, D (n+1) →+ D n}
    (r : katoCompatible22 α →+ katoCompatible22 β) (l : katoCompatible22 α →+ katoCompatible22 γ)
    (L : katoCompatible22 β →+ katoCompatible22 δ) (R : katoCompatible22 γ →+ katoCompatible22 δ)
    (rn : ∀ n, A n →+ B n) (ln : ∀ n, A n →+ C n)
    (Ln : ∀ n, B n →+ D n) (Rn : ∀ n, C n →+ D n)
    (hr : ∀ a n, (r a).val n = rn n (a.val n)) (hl : ∀ a n, (l a).val n = ln n (a.val n))
    (hL : ∀ b n, (L b).val n = Ln n (b.val n)) (hR : ∀ b n, (R b).val n = Rn n (b.val n))
    (sq : ∀ n x, Ln n (rn n x) = Rn n (ln n x)) (a : katoCompatible22 α) :
    L (r a) = R (l a) := by
  apply Subtype.ext
  funext n
  rw [hL, hR, hr, hl, sq]

theorem katoLocalNormalize23 {p : ℕ} [Fact p.Prime] {A B H U V W : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup H] [AddCommGroup U]
    [AddCommGroup V] [AddCommGroup W] [Module ℚ_[p] H] [Module ℚ_[p] U]
    [Module ℚ_[p] V] [Module ℚ_[p] W]
    (lift : A →+ H) (target : B →+ W)
    (clear : ∀ x, ∃ n : ℕ, ∃ a, (p : ℚ_[p]) ^ n • x = lift a)
    (left right : A →+ B) (sq : ∀ a, left a = right a)
    (c : H →ₗ[ℚ_[p]] U) (l : H →ₗ[ℚ_[p]] V)
    (L : U →ₗ[ℚ_[p]] W) (C : V →ₗ[ℚ_[p]] W)
    (hl : ∀ a, L (c (lift a)) = target (left a))
    (hr : ∀ a, C (l (lift a)) = target (right a))
    (d : ℚ_[p]) (x : H) : L (d • c x) = d • C (l x) := by
  obtain ⟨n,a,ha⟩ := clear x
  have hp : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have e : (p : ℚ_[p]) ^ n • L (c x) = (p : ℚ_[p]) ^ n • C (l x) := by
    rw [← map_smul, ← map_smul, ha, hl, ← map_smul, ← map_smul, ha, hr, sq]
  have h := congrArg (fun z : W => ((p : ℚ_[p]) ^ n)⁻¹ • z) e
  simp only [inv_smul_smul₀ hp] at h
  rw [map_smul, h]

#print axioms katoLocalNormalize23
#print axioms katoLocal23
#print axioms katoLocalTower23
end Q484.Signed
