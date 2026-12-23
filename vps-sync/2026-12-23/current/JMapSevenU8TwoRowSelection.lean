import Q484.Local.SelectedGrid
import Q484.SingleCrystal.ChainJointSelection
import Q484.Local.GreedySize

namespace Q484.Local
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {I J A : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The index and the translate of each block precede every test, so two
families on the same sample may use this single partition. -/
def U8BlockIndex {R : Type} [AddCommGroup R] [Fintype R]
    (S : Finset R) (c : ℕ) : Prop :=
  ∀ d : ℕ, ∃ (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g)),
    rem.card * d < Fintype.card R ∧
    (d^2 ≤ S.card → (blocks.card + rem.card)*d ≤ 2*Fintype.card R) ∧
    (∀ B : ↥blocks, S.card ≤ B.val.card*d) ∧
    (∀ g, greedyWidth rem blocks g ≤ S.card) ∧
    ∀ g, ∃ (x : R) (emb : Fin (greedyWidth rem blocks g) ↪ ↥S),
      (∀ i, x + (emb i).val = idx.symm ⟨g,i⟩) ∧
      ∀ P : R → Prop, (∀ a, (S.filter fun y => ¬ P (a+y)).card ≤ c) →
        (univ.filter fun i : Fin (greedyWidth rem blocks g) => ¬ P (idx.symm ⟨g,i⟩)).card ≤ c

theorem u8BlockIndex {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]
    (S : Finset R) (hs : S.Nonempty) (c : ℕ) : U8BlockIndex S c := by
  unfold U8BlockIndex
  intro d
  obtain ⟨rem,blocks,idx,hr,hl,hw,repr⟩ := greedyIndexAll S hs d
  refine ⟨rem,blocks,idx,hr,fun hd => greedy_size rem blocks idx S.card d hd hr hl,hl,hw,?_⟩
  intro g
  obtain ⟨x,e,he⟩ := repr g
  refine ⟨x,e,he,?_⟩
  intro P hp
  let f := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  rw [← card_image_of_injective _ inj]
  refine (card_le_card ?_).trans (hp x)
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  refine mem_filter.mpr ⟨(e i).property,?_⟩
  change ¬ P (x + (e i).val)
  rw [he]
  exact (mem_filter.mp hi).2

private theorem u8ImageCount {X R : Type} [DecidableEq R]
    (S : Finset X) (π : X → R) (P : R → Prop) (c : ℕ)
    (h : (S.filter fun y => ¬ P (π y)).card ≤ c) :
    ((S.image π).filter fun y => ¬ P y).card ≤ c := by
  have hcard : ((S.filter fun y => ¬ P (π y)).image π).card ≤
      (S.filter fun y => ¬ P (π y)).card := card_image_le
  refine (card_le_card ?_).trans (hcard.trans h)
  intro y hy
  obtain ⟨hm,bad⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,bad⟩,rfl⟩

variable {R₀ R₁ L₀ L₁ W₀ W₁ : Type}
    [AddCommGroup R₀] [Fintype R₀] [DecidableEq R₀]
    [AddCommGroup R₁] [Fintype R₁] [DecidableEq R₁] [Fintype W₀] [Fintype W₁]

theorem u8TwoRowSelection {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2*g)) (e₀ : (J → A) ↪ R₀) (e₁ : (J → A) ↪ R₁)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv₀ : Finset L₀) (recv₁ : Finset L₁) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv₀.card + Fintype.card W₀)*Fintype.card R₀ +
      (recv₁.card + Fintype.card W₁)*Fintype.card R₁) * (Fintype.card I).choose c) < q^c)
    (accept₀ : ↥recv₀ → R₀ → Prop) (arch₀ : W₀ → R₀ → Prop)
    (accept₁ : ↥recv₁ → R₁ → Prop) (arch₁ : W₁ → R₁ → Prop)
    (good₀ : (I → J → A) → L₀ → R₀ → Prop)
    (good₁ : (I → J → A) → L₁ → R₁ → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : J → A => ¬ accept₀ v (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (hw₀ : ∀ w x, (univ.filter fun a : J → A => ¬ arch₀ w (x + e₀ a)).card*q ≤ Fintype.card (J → A))
    (ha₁ : ∀ v x, (univ.filter fun a : J → A => ¬ accept₁ v (x + e₁ a)).card*q ≤ Fintype.card (J → A))
    (hw₁ : ∀ w x, (univ.filter fun a : J → A => ¬ arch₁ w (x + e₁ a)).card*q ≤ Fintype.card (J → A)) :
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₀) x, accept₀ v x → good₀ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv₁) x, accept₁ v x → good₁ f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv₀, ∀ x,
      (univ.filter fun i => ¬ good₀ f l (x + e₀ (f i))).card ≤ c) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv₁, ∀ x,
      (univ.filter fun i => ¬ good₁ f l (x + e₁ (f i))).card ≤ c) →
    ∃ (f : I → J → A) (S₀ : Finset R₀) (S₁ : Finset R₁),
      f ∉ incidence ∧ Function.Injective f ∧
      S₀ = univ.image (fun i => e₀ (f i)) ∧ S₁ = univ.image (fun i => e₁ (f i)) ∧
      S₀.Nonempty ∧ S₁.Nonempty ∧ S₀.card = Fintype.card I ∧ S₁.card = Fintype.card I ∧
      (∀ l x, (S₀.filter fun y => ¬ good₀ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₀.filter fun y => ¬ arch₀ w (x+y)).card ≤ c) ∧
      (∀ l x, (S₁.filter fun y => ¬ good₁ f l (x+y)).card ≤ c) ∧
      (∀ w x, (S₁.filter fun y => ¬ arch₁ w (x+y)).card ≤ c) ∧
      U8BlockIndex S₀ c ∧ U8BlockIndex S₁ c := by
  intro incidence recvGood₀ recvGood₁ other₀ other₁
  let e : (J → A) ↪ (R₀ × R₁) := ⟨fun a => (e₀ a,e₁ a),
    fun _ _ h => e₀.injective (congrArg Prod.fst h)⟩
  let T₀ := (↥recv₀ ⊕ W₀) × R₀
  let T₁ := (↥recv₁ ⊕ W₁) × R₁
  let bad : T₀ ⊕ T₁ → Finset (J → A) := Sum.elim
    (fun t => univ.filter fun a => ¬ Sum.elim accept₀ arch₀ t.1 (t.2 + e₀ a))
    (fun t => univ.filter fun a => ¬ Sum.elim accept₁ arch₁ t.1 (t.2 + e₁ a))
  have hb : ∀ t ∈ univ, (bad t).card ≤ Fintype.card (J → A) / q := by
    rintro (⟨v | w,x⟩ | ⟨u | z,y⟩) _
    · exact (Nat.le_div_iff_mul_le hq).mpr (ha₀ v x)
    · exact (Nat.le_div_iff_mul_le hq).mpr (hw₀ w x)
    · exact (Nat.le_div_iff_mul_le hq).mpr (ha₁ u y)
    · exact (Nat.le_div_iff_mul_le hq).mpr (hw₁ z y)
  have budget : 3 * ((univ : Finset (T₀ ⊕ T₁)).card * (Fintype.card I).choose c) < q^c := by
    simpa only [T₀,T₁,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] using ht
  let ok := fun (f : I → J → A) => Sum.elim
    (fun l (x : R₀ × R₁) => Sum.elim (good₀ f) arch₀ l x.1)
    (fun l (x : R₀ × R₁) => Sum.elim (good₁ f) arch₁ l x.2)
  have cover : ∀ f ∉ incidence, Function.Injective f → ∀ l x,
      (∃ t ∈ univ, ∀ i, ¬ ok f l (x + e (f i)) → f i ∈ bad t) ∨
      (univ.filter fun i => ¬ ok f l (x + e (f i))).card ≤ c := by
    rintro f hf inj ((l | w) | (v | z)) x
    · by_cases hl : l ∈ recv₀
      · refine Or.inl ⟨.inl (.inl ⟨l,hl⟩,x.1),mem_univ _,fun i h => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        exact fun h' => h (recvGood₀ f hf inj ⟨l,hl⟩ _ h')
      · exact Or.inr (other₀ f hf inj l hl x.1)
    · exact Or.inl ⟨.inl (.inr w,x.1),mem_univ _,fun i h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · by_cases hv : v ∈ recv₁
      · refine Or.inl ⟨.inr (.inl ⟨v,hv⟩,x.2),mem_univ _,fun i h => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        exact fun h' => h (recvGood₁ f hf inj ⟨v,hv⟩ _ h')
      · exact Or.inr (other₁ f hf inj v hv x.2)
    · exact Or.inl ⟨.inr (.inr z,x.2),mem_univ _,fun i h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨f,S,hf,inj,eq,nonempty,_,allRows⟩ :=
    selectedProduct hN hg hA e loci hbad univ bad c _ q hb hq hc
      (Nat.div_mul_le_self _ _) hi hp budget ok cover
  have eq₀ : S.image Prod.fst = univ.image (fun i => e₀ (f i)) := by
    rw [eq,image_image] <;> rfl
  have eq₁ : S.image Prod.snd = univ.image (fun i => e₁ (f i)) := by
    rw [eq,image_image] <;> rfl
  refine ⟨f,_,_,hf,inj,eq₀,eq₁,nonempty.image Prod.fst,nonempty.image Prod.snd,?_,?_,?_,?_,?_,?_,
    u8BlockIndex _ (nonempty.image Prod.fst) c,u8BlockIndex _ (nonempty.image Prod.snd) c⟩
  · have inj₀ : Function.Injective (fun i => e₀ (f i)) := e₀.injective.comp inj
    rw [eq₀,card_image_of_injective _ inj₀,card_univ]
  · have inj₁ : Function.Injective (fun i => e₁ (f i)) := e₁.injective.comp inj
    rw [eq₁,card_image_of_injective _ inj₁,card_univ]
  · intro l x
    exact u8ImageCount S Prod.fst (fun y => good₀ f l (x+y)) c (allRows (.inl (.inl l)) (x,0))
  · intro w x
    exact u8ImageCount S Prod.fst (fun y => arch₀ w (x+y)) c (allRows (.inl (.inr w)) (x,0))
  · intro l x
    exact u8ImageCount S Prod.snd (fun y => good₁ f l (x+y)) c (allRows (.inr (.inl l)) (0,x))
  · intro w x
    exact u8ImageCount S Prod.snd (fun y => arch₁ w (x+y)) c (allRows (.inr (.inr w)) (0,x))

#print axioms u8BlockIndex
#print axioms u8TwoRowSelection
end Q484.Local
