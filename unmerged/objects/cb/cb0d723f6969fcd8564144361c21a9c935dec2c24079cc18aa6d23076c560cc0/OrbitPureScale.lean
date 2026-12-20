import Q484.HeightFull.OrbitPureCorrection
namespace Q484.Height
open Q484.Crystal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {N n d : ℕ} [NeZero N] {B E I Γ : Type} [AddCommGroup B] [AddCommGroup E]
    [LinearOrder I] [Group Γ] [DistribMulAction Γ B]

theorem orbitScaleRecover (hn : n.Coprime N) (x : B) (hx : N • x = 0) :
    n.gcdA N • (n • x) = x := by
  have e := congrArg (fun z : ℤ => z • x) (Nat.gcd_eq_gcd_ab n N)
  simp only [hn.gcd_eq_one,Nat.cast_one,one_smul,add_smul,mul_smul,natCast_zsmul] at e
  rw [smul_comm N (n.gcdB N),hx,smul_zero,add_zero,smul_comm n] at e
  exact e.symm

theorem orbitScaleTranslate (hn : n.Coprime N) (γ : Γ) (z : B) :
    Function.Injective (fun t : killedBy N B => γ • (z + n • t.val)) := by
  intro a b he
  have eq : n • a.val = n • b.val := add_left_cancel (MulAction.injective γ he)
  exact Subtype.ext ((orbitScaleRecover hn _ a.property).symm.trans
    ((congrArg (fun t : B => n.gcdA N • t) eq).trans (orbitScaleRecover hn _ b.property)))

variable (β : killedBy N B ≃+ ZMod N × ZMod N) (idx : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
theorem orbitScaleSample (hn : n.Coprime N) (side : Bool) (s : Finset Rows)
    (hi : ∀ j, Set.InjOn (purePair (N := N) idx side j) ↑s)
    (γ : Γ) (x : Rows) (j : Fin 2) :
    Set.InjOn (fun y : Rows => γ • (n • orbitPurePoint β ((x+y) ∘ idx.symm) side j)) ↑s := by
  intro y hy w hw he
  have eq : β.symm (purePair idx side j x + purePair idx side j y) =
      β.symm (purePair idx side j x + purePair idx side j w) := by
    apply orbitScaleTranslate hn γ (0:B)
    simp only [zero_add]
    cases side <;> exact he
  exact hi j hy hw (add_left_cancel (β.symm.injective eq))

theorem orbitScalePureNonzero (hn : n.Coprime N) (side : Bool) (x : Rows)
    (hx : x ∉ pureSet β idx side) (γ : Γ) (j : Fin 2) :
    γ • (n • orbitPurePoint β (x ∘ idx.symm) side j) ≠ 0 := by
  intro he
  have eq : β.symm (purePair idx side j x) = 0 := by
    apply orbitScaleTranslate hn γ (0:B)
    simp only [zero_add,ZeroMemClass.coe_zero,smul_zero]
    cases side <;> exact he
  have hz : Multiplicative.ofAdd x ∈ orbitPureZero β idx side j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h := congrArg Subtype.val eq
    cases side <;> exact h
  apply hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  fin_cases j
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

theorem orbitScaleUniform (hn : n.Coprime N) (side : Bool) (s : Finset Rows)
    (hi : ∀ j, Set.InjOn (purePair (N := N) idx side j) ↑s) {c : ℕ} (bad : Finset Rows)
    (x : Rows) (h : (s.filter fun y => x+y ∈ bad).card ≤ c) :
    (s.filter fun y => x+y ∈ bad ∨ ∃ γ : Γ, ∃ j : Fin 2,
      γ • (n • orbitPurePoint β ((x+y) ∘ idx.symm) side j) = 0).card ≤ c+2 := by
  refine (Finset.card_le_card ?_).trans (pureSample β idx side s hi bad x h)
  intro y hy
  obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨hs,Finset.mem_union.mpr ?_⟩
  rcases hb with hb | ⟨γ,j,hj⟩
  · exact Or.inl hb
  exact Or.inr (by_contra fun e => orbitScalePureNonzero β idx hn side _ e γ j hj)

theorem orbitScaleGrid {F T J : Type} [Field F] (Q : E)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (proj : ZMod N → E → (Bool → Fin 2 → B) → T → J → F)
    (x : Multiplicative Rows) :
    let w := x.toAdd ∘ idx.symm
    orbitProjectiveGrid Q basis β idx (n:ℤ)
      (fun a z Y => proj a z (fun side j => n • Y side j)) x =
    proj (w .scalar) ((w .scalar).val • (n • Q) + n • (basis.symm (columnSplit I N w).1.2).val)
      (fun side j => n • orbitPurePoint β w side j) := by
  intro w
  unfold orbitProjectiveGrid orbitMarkedPoint
  dsimp only
  rw [natCast_zsmul,smul_add,smul_comm n ((columnSplit I N (x.toAdd ∘ idx.symm)).1.1.val)]
  rfl
theorem orbitScaleProjectiveMap {F L T J : Type} [Field L] [Field F] [Algebra L F]
    [DistribMulAction (F ≃ₐ[L] F) E] [DistribMulAction (F ≃ₐ[L] F) B]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (P Q : E) (hQ : N • Q = P) (fixed : ∀ g : F ≃ₐ[L] F, g • P = P)
    (basis : killedBy N E ≃+ TorsionCoords I N) (n : ℕ)
    (proj : ZMod N → E → (Bool → Fin 2 → B) → T → J → F)
    (hp : ∀ (γ : F ≃ₐ[L] F) a z Y t, ∃ u : Fˣ, ∀ j,
      γ (proj a z Y t j) = (u : F) * proj a (γ • z) (fun s i => γ • Y s i) t j)
    (γ : F ≃ₐ[L] F) (x : Multiplicative Rows) (t : T) :
    let A := columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) γ
    let point := orbitProjectiveGrid Q basis β idx (n:ℤ)
      (fun a z Y => proj a z (fun side j => n • Y side j))
    ∃ u : Fˣ, ∀ j, γ (point x t j) = (u : F) * point (orbitGridPerm idx A x) t j := by
  refine orbitProjectiveGrid_map P Q hQ fixed basis β idx (n:ℤ)
    (fun a z Y => proj a z (fun side j => n • Y side j)) ?_ γ x t
  intro g a z Y t
  simpa only [smul_comm g n] using hp g a z (fun side j => n • Y side j) t

theorem orbitScaleBadTranslate {A : Type} [AddCommGroup A] (hn : n.Coprime N)
    (s : Finset (killedBy N A)) (bad : Set A) {c : ℕ}
    (h : ∀ z : A, (s.filter fun t => z + t.val ∈ bad).card ≤ c) (z : A) (hz : N • z = 0)
    (hb : ∀ t : A, N • t = 0 → n • t ∈ bad → t ∈ bad) :
    (s.filter fun t => z + n • t.val ∈ bad).card ≤ c := by
  refine (Finset.card_le_card ?_).trans (h (n.gcdA N • z))
  intro t ht
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hb _ ?_ ?_⟩
  · rw [smul_add,smul_comm N (n.gcdA N),hz,smul_zero,t.property,add_zero]
  · rw [smul_add,smul_comm n (n.gcdA N),orbitScaleRecover hn z hz]
    exact (Finset.mem_filter.mp ht).2
theorem orbitScalePullSample {A : Type} [AddCommGroup A] (hn : n.Coprime N)
    (s : Finset (killedBy N A)) :
    ∃ f : killedBy N A ↪ killedBy N A, (∀ t, n • (f t).val = t.val) ∧
      (s.map f).card = s.card ∧ ∀ z : A, ∀ good : A → Prop,
        ((s.map f).filter fun t => good (z + n • t.val)).card =
          (s.filter fun t => good (z + t.val)).card := by
  let g : killedBy N A → killedBy N A := fun t => ⟨n.gcdA N • t.val,by
    change N • (n.gcdA N • t.val) = 0
    rw [smul_comm N (n.gcdA N),t.property,smul_zero]⟩
  have hg (t : killedBy N A) : n • (g t).val = t.val := by
    change n • (n.gcdA N • t.val) = _
    rw [smul_comm n (n.gcdA N),orbitScaleRecover hn _ t.property]
  have hi : Function.Injective g := by
    intro a b e
    exact Subtype.ext ((hg a).symm.trans ((congrArg (fun t : killedBy N A => n • t.val) e).trans (hg b)))
  let f : killedBy N A ↪ killedBy N A := ⟨g,hi⟩
  refine ⟨f,hg,Finset.card_map f,?_⟩
  intro z good
  have hf (t : killedBy N A) : n • (f t).val = t.val := hg t
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  ext t
  simp only [Finset.mem_filter,Function.comp_apply,hf]
end
#print axioms orbitScalePullSample
#print axioms orbitScaleProjectiveMap
#print axioms orbitScaleBadTranslate
#print axioms orbitScaleGrid
#print axioms orbitScaleSample
#print axioms orbitScaleUniform
end Q484.Height




