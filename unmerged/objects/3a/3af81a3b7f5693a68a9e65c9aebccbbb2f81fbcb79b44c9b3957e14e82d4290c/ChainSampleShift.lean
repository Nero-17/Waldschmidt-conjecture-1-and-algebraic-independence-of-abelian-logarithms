import Q484.SingleCrystal.ChainJointSelection
import Q484.Local.SynchronousLettersBounds
import Q484.MovingCompare.GroupWindowBounds
import Q484.MovingCompare.GroupExpense
import Q484.PositiveSection.LetterReindex
import Q484.AddChange.LetterSum
import Q484.Local.SynchronousSample
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000 in
theorem curveSampleShift {F J A I D S : Type} [Field F] [NumberField F]
    [Fintype S] [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup I] [Fintype I] [DecidableEq I]
    {P : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    (fw : complexBallApproximation F) (R : ℝ) (hr : 1 ≤ R)
    (hsz : Fintype.card P = ⌈R^31⌉₊^2) {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA₀ : Fintype.card A = N ^ (2*g)) (embed : (J → A) ↪ I)
    (loci : ∀ K : Finset P, J → Finset (↥K → A))
    (hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv : Finset (FinitePlace F)) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card P) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card P).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card I) *
      (Fintype.card P).choose c) < q^c)
    (accept : ↥recv → I → Prop) (arch : (InfinitePlace F) → I → Prop)
    (good : (P → J → A) → (FinitePlace F) → I → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (J → A))
    (hw : ∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) :
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv) x, accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv, ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ c) →
    ∀ (B : ℕ) (H : ℝ), 0 ≤ H → ballThreshold F + Fintype.card P * H ≤ B * Real.log 2 →
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (idx : Y ≃ I × D) (letters : S → Matrix Y Y F),
    let raw := fun t : Option S => (Option.elim t 1 letters).submatrix idx.symm idx.symm
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (i,k) (i,r) = z) H) →
    (∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0) →
    ∀ (aa : InfinitePlace F → ℝ) (aMax Hbudget : ℝ),
    (∀ l, 0 ≤ aa l) → (∀ l, aa l ≤ aMax) →
    (∀ (l : InfinitePlace F) u i, arch l i → ∀ k r,
      ‖l.embedding (raw u (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l) →
    (∀ f ∉ incidence, Function.Injective f →
      ∃ b : FinitePlace F → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
      ∀ (l : FinitePlace F) u i, good f l i → ∀ k r, l (raw u (i,k) (i,r)) ≤ (2 : ℝ)^b l) →
    ∀ (m exponent : ℕ), 1 ≤ m → 29 ≤ exponent → 4 ≤ R →
    (Fintype.card P : ℝ) ≤ 4*R^62 → (c:ℝ) ≤ R →
    0 ≤ aMax → aMax ≤ m*R^(exponent+72) →
    (B:ℝ) ≤ m*R^(exponent+72) → Hbudget ≤ m*R^(exponent+72) →
    ∃ shift : Matrix Y Y F,
      ((1-shift).rank:ℝ)*R^31 ≤ Fintype.card Y * (2*(c:ℝ)) ∧
      let shifted := fun t : Option S => Option.elim t 1 letters * shift
      jointEnvelope (fun z => ∃ t i j, shifted t i j = z)
        ((m:ℝ)*R^(exponent+101)*Real.log 2) ∧
      ∀ (ψ : F →+* ℂ) t i j, ‖ψ (shifted t i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(exponent+101)) := by
  intro incidence hrecv hother B H hh hb Y _ _ idx letters raw hrow block aa aMax Hbudget haa hmax harch hfin
  intro m exponent hm he hr₀ hT hc₀ hpos h₁ h₂ h₃
  let T := Fintype.card P
  let extra := ((c + T*c + (T*c+1) : ℕ) : ℝ)
  have hA : 0 ≤ extra := by unfold extra; positivity
  have hcst := group_extra T c
  obtain ⟨f,sample,hfi,hinj,_,hs,hcard,hf,ha⟩ := curveJointSelection hN hg hA₀ embed loci hbad
    recv c q hq hc hcg hi hp ht accept arch good ha₀ hw hrecv hother
  obtain ⟨b,hb₀,hbudget,reg⟩ := hfin f hfi hinj
  have hf' : ∀ l x, (sample.filter fun y => x+y ∈ (univ.filter fun i => ¬ good f l i)).card ≤ c :=
    fun l x => by simpa only [mem_filter,mem_univ,true_and] using hf l x
  have ha' : ∀ l x, (sample.filter fun y => x+y ∈ (univ.filter fun i => ¬ arch l i)).card ≤ c :=
    fun l x => by simpa only [mem_filter,mem_univ,true_and] using ha l x
  have h := synchronous_letters_bounds fw sample hs ⌈R^31⌉₊ B c (by rw [hcard,hsz]) R
    (zero_le_one.trans hr) (Nat.le_ceil _) _ _ hf' ha' H hh (by rw [hcard]; exact hb)
    raw hrow b aa block
    (fun l u i hi => reg l u i (by simpa using hi))
    (fun l u i hi => harch l u i (by simpa using hi))
    extra Hbudget hA (by rw [hcard]; exact hcst) hb₀ haa hbudget aMax hmax
  rw [hcard] at h
  obtain ⟨U,hU,env,_,hinf,_⟩ := h
  have h₄ : exponent-29+101 = exponent+72 := by omega
  have h₅ : exponent-29+130 = exponent+101 := by omega
  obtain ⟨_,_,hsize,hcost⟩ := group_window_bounds T c 0 1 1 B m (exponent-29)
    aMax Hbudget R hm hr₀ hT hc₀ (by simpa using zero_le_one.trans hr)
    (by simpa using hr) (by simp) hpos (by rwa [h₄]) (by rwa [h₄]) (by rwa [h₄])
  rw [h₅] at hsize hcost
  simp only [Nat.cast_one,one_mul,pow_one] at hsize hcost
  refine ⟨U.submatrix idx idx,by rw [letterReindexRank,Fintype.card_congr idx]; exact hU,?_⟩
  intro shifted
  have hmap (t : Option S) (i j : Y) : shifted t i j = (raw t * U) (idx i) (idx j) := by
    change _ = ((raw t * U).submatrix idx idx) i j
    rw [letterReindexMul]
    have heq : (raw t).submatrix idx idx = Option.elim t 1 letters := by
      ext a b
      simp only [raw, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [heq]
  refine ⟨jointEnvelope.mono env ?_ hcost,?_⟩
  · rintro z ⟨t,i,j,rfl⟩
    exact ⟨t,idx i,idx j,(hmap t i j).symm⟩
  intro ψ t i j
  rw [hmap]
  have hψ := hinf (InfinitePlace.mk ψ) t (idx i) (idx j)
  rw [InfinitePlace.norm_embedding_eq] at hψ
  have ha' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (hmax (InfinitePlace.mk ψ))
  refine hψ.trans (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans hsize))
  gcongr

end Q484.MovingCompare
