import Q484.HeightFull.RankFineLimit
namespace Q484.Height
variable (p : ℕ) (X : Type*) [AddCommGroup X]

theorem rankFineLevelStep (n : ℕ) : rankFineLevel p X (n+1) ≤ rankFineLevel p X n := by
  rintro _ ⟨x,rfl⟩
  refine ⟨p • x, ?_⟩
  change p^n • (p • x) = p^(n+1) • x
  rw [pow_succ,mul_smul]

def rankFineReduce (n : ℕ) : X ⧸ rankFineLevel p X (n+1) →+ X ⧸ rankFineLevel p X n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id X) (rankFineLevelStep p X n)

def rankFineFamily : AddSubgroup (∀ n : ℕ, X ⧸ rankFineLevel p X n) where
  carrier := {a | ∀ n, rankFineReduce p X n (a (n+1)) = a n}
  zero_mem' := fun n => map_zero _
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply,map_add,ha n,hb n]
  neg_mem' := by
    intro a ha n
    simp only [Pi.neg_apply,map_neg,ha n]

def rankFineSequence : rankFineLimit p X →+ rankFineFamily p X where
  toFun y := ⟨fun n => rankFineLimitProjection p X n y, by
    obtain ⟨x,rfl⟩ := rankFineLimitSurjective p X y
    exact fun _ => rfl⟩
  map_zero' := by ext n; exact map_zero (rankFineLimitProjection p X n)
  map_add' := by intro a b; ext n; exact map_add (rankFineLimitProjection p X n) a b

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]

theorem rankFineSequenceBijective : Function.Bijective (rankFineSequence p X) := by
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := rankFineLimitSurjective p X a
    obtain ⟨y,rfl⟩ := rankFineLimitSurjective p X b
    apply QuotientAddGroup.eq.mpr
    apply AddSubgroup.mem_iInf.mpr
    intro n
    exact QuotientAddGroup.eq.mp (congrArg (fun z : rankFineFamily p X => z.val n) h)
  · intro a
    let S := fun n => {x : X | (QuotientAddGroup.mk x : X ⧸ rankFineLevel p X n) = a.val n}
    have hs (n : ℕ) : IsClosed (S n) := by
      haveI : IsClosed ((rankFineLevel p X n) : Set X) :=
        (isCompact_range (continuous_const_smul (p^n : ℕ) : Continuous (fun x : X => p^n • x))).isClosed
      obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective (rankFineLevel p X n) (a.val n)
      have eq : S n = (fun x : X => -x + y) ⁻¹' (rankFineLevel p X n : Set X) := by
        ext x
        change (QuotientAddGroup.mk x : X ⧸ rankFineLevel p X n) = a.val n ↔ _
        rw [← hy]
        exact QuotientAddGroup.eq
      rw [eq]
      exact IsClosed.preimage (by fun_prop) ‹IsClosed ((rankFineLevel p X n) : Set X)›
    have step (n : ℕ) : S (n+1) ⊆ S n := by
      intro x hx
      exact (congrArg (rankFineReduce p X n) hx).trans (a.property n)
    have ne (n : ℕ) : (S n).Nonempty :=
      QuotientAddGroup.mk'_surjective (rankFineLevel p X n) (a.val n)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S step ne (hs 0).isCompact hs
    refine ⟨rankFineLimitMap p X x,Subtype.ext (funext fun n => ?_)⟩
    exact Set.mem_iInter.mp hx n

noncomputable def rankFineEquiv : rankFineLimit p X ≃+ rankFineFamily p X :=
  AddEquiv.ofBijective _ (rankFineSequenceBijective p X)

end Q484.Height
#print axioms Q484.Height.rankFineEquiv
