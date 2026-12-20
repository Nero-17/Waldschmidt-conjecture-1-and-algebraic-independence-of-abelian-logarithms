import Q484.SingleCrystal.DyadicStreamModelFiberCorrected22
import Q484.SingleCrystal.DyadicStreamBox
import Q484.SingleCrystal.DyadicStreamLetterExpansion
namespace Q484.NodeVary
open Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
open Q484.SingleCrystal Q484.CompareFull Q484.Corners Q484.TraceNext Q484.HeightGrid
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem streamBoxModelFiberCorrected22 {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) :
    ∀ᶠ i in atTop, 
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    ∀ {K : Type} [Field K] [NumberField K] {G : Type} [Nonempty β] 
    [Group G] [Fintype G] [DecidableEq G] [NeZero N]

    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    {s : ℕ},

    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let side := ⌊(M:ℝ)*(deg i:ℝ)^(2*a₀)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ {L₀ V : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (op : ↥places → BoundedFrequency d M →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : (Fin j → Fin d) → MvPolynomial V K)
    (χ : (Fin j × β) → G → G →* Kˣ) (ζ : K) (q : (Fin j × β) → G → Fin d → ZMod N)
    (idx : Fin k ≃ Fin j × β × Fin d) (pick : Fin s × Bool → Fin j → β × Fin d)
    {c deleted : ℕ} {rightCost : ℕ} (hR : 0 < R)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (π : ↥places → Equiv.Perm (JetIndex d J₀ × G))
    (except : ↥places → BoundedFrequency d M → Finset G)
    (lift : ↥places → BoundedFrequency d M → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(rightCost:ℝ)))
    (hl : ∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(rightCost:ℝ)))
    (hd' : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ)+4*(rightCost:ℝ) ≤ R) (hstage : 1 ≤ A)
    (t₀ : Fin s × Bool)
    {total r : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let a := uniformActive (N^total) r V₀
    let expand : Ξ → List (SingleAlphabet (Fin j × β) d M) := rawExpansion (m:=M) idx pick t₀
    let base := fun v (node : V → Fin size) l =>
      (modelReplacement P₀ full M J J₀ (fun _ => op v) w χ ζ q l).map (eval (fun i => ((node i).val : K)))
    let Z := fun v node l => ((expand l).map (base v node)).prod
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (op v u) * (waveShear (π v) corr).map
      (MvPolynomial.C : K →+* MvPolynomial V K) + (lift v u).map MvPolynomial.C
    let letters := fun v => modelReplacement P₀ full M J J₀ (fun _ => repl v) w χ ζ q
    let polyL := fun v l => ((expand l).map (letters v)).prod
    let loss := ⌊(Fintype.card X:ℝ)/R^30⌋₊
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    (∀ v₀ : ↥places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∃ (ι : Type) (inst : Fintype ι),
      letI := inst
      ∃ (n₀ : ℕ) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
        (B' : Matrix (Fin n₀) ι ℤ) (r₀ : (Fin j → Fin d) ≃ ι)
        (Sg : AddSubgroup (ι → ZMod N)) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin j → Fin d) → ℂ) (u : Fin n₀ → ℂ) (Wmax : ℝ),
      let v := fun t y => A' (enum y) t
      0 < n₀ ∧ n₀ ≤ b ∧ B' * A' = 1 ∧
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
      Wmax ≤ 2^(precision a₀ M (deg i)*R^(10*z)) ∧
      BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*precision a₀ M (deg i)*R^power))
        (Pwide := precision a₀ M (deg i)) (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
        r₀ Sg P₀ φ.toRingHom B direction side ⌈R⌉₊ tol (Z v₀ node) Wmax ∧
      Sg.index = M ∧
      (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ)) →
    ∀ {r₁ : ℕ}, r₁ + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)) ≤ Fintype.card X/(2*A^500) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
    OrbitFiber (m₂:=M) (fun l => (streamLetters places polyL v l).map (eval (fun i => ((node i).val : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [streamBoxFiber scale j d hj C z a₀ hz ha₀ hd e power hp] with i run
  intro M R A N x J b β k J₀ K _ _ G _ _ _ _ _ P₀ _ _ s
  intro P₁ W₀ W full X Ξ Y V₀ side tol L₀ V _ _ _ size places op w χ ζ q idx pick
  intro c deleted rightCost hR corr π except lift hbad ht hl hd' hc hstage t₀
  intro total r T hr hsel hn hrT hT hx hx₀ a expand base Z mask repl letters polyL loss
  intro hs hcard hsize hscale models r₁ hrank
  have hvol : Fintype.card (Fin a) * Fintype.card (Fin r) * Fintype.card Y ≤ 2^A := by
    simpa only [Fintype.card_fin] using hsize
  have hlen : ∀ l, (expand l).length ≤ j := by
    rintro ⟨t,z⟩
    cases z with
    | inl z => simp [expand,rawExpansion]
    | inr b => simpa [expand,rawExpansion] using (Nat.le_trans (by decide : 1 ≤ 2) hj)
  have pre := run (K:=K) (G:=G) (s:=s) (L₀:=L₀) (V:=V) (size:=size) (r₁:=r₁ + (waveIndices x).card * (j * (3 * 2^j) * (j*loss)))
    P₀ places Z t₀ T hr hsel hn hrT hT hx hx₀ hs hcard hsize hscale models hrank
  exact streamModelFiberCorrected22 (rightCost:=rightCost) (K:=K) (β:=β) (G:=G) (Vars:=V) (k:=j) (d:=d) (N:=N)
    (Ξ:=Ξ) (n:=j) (s:=s) (U:=A) (c:=c) (deleted:=deleted) (R:=R)
    (L:=L₀) (size:=size) (m₂:=M) (Y:=Y) (A:=Fin a) (I:=Fin r)
    (bound:=(2:ℝ)^((M:ℝ)^(10:ℝ))) (B₁:=(2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
    (b₁:=(2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (α:=tol+tol)
    (r₁:=r₁) (x:=x) places P₀ full M J J₀ op w χ ζ q hR corr π except lift hbad ht hl hd' hc
    expand hlen (fun t l => (t,l)) hstage hvol
    pre

#print axioms streamBoxModelFiberCorrected22
end Q484.NodeVary

