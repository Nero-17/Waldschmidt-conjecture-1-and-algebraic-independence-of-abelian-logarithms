import Q484.SingleCrystal.DyadicStreamBoxModelCorrected22
import Q484.Katz.Entry77MinorPackActual
namespace Q484.Katz
open Q484.NodeVary Q484.MovingCompare Q484.Stopping
open Real (log exp)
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
theorem entry77MinorPackFiberCorrected22 {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power)
    {κ : Type} [Fintype κ] (word : (Fin j → Fin d) ≃ κ) :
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
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [Nonempty β] [NeZero N] (S : AddSubgroup (κ → ZMod N)), S.index = M →
    ∀ (idx : Fin k ≃ Fin j × β × Fin d),
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N word).toAddMonoidHom) : Set ((Fin j → Fin d) → ZMod N))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let total := b*full.card
    let s := gridS j M
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log A
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V₀
    let ρ := ⌊(a:ℝ)*r*H*((A:ℝ)^500)⁻¹⌋₊
    0 < Fintype.card X ∧ Fintype.card X ≤ 2^(A/2) ∧
    Fintype.card X = N^total * H ∧
    0 < H ∧ 0 < total ∧ 0 < total*s ∧ 40 ≤ (A:ℝ) ∧ ((total*s:ℕ):ℝ) ≤ A ∧ 0 < D ∧
    Packing (total*s) D A (Fintype.card (Fin a)) (Fintype.card (Fin r)) (Fintype.card Y) ρ ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((A:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
    D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) ∧
    Fintype.card Y ≤ 2^(2*A^2) ∧
    (let Ξ := (Fin (total*s) × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let side := ⌊(M:ℝ)*(deg i:ℝ)^(2*a₀)*R^C⌋₊
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ {K L₀ V : Type} [Field K] [NumberField K] [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (op : ↥places → BoundedFrequency d M →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : (Fin j → Fin d) → MvPolynomial V K)
    (χ : (Fin j × β) → G → G →* Kˣ) (ζ : K) (q : (Fin j × β) → G → Fin d → ZMod N)
    (pick : Fin (total*s) × Bool → Fin j → β × Fin d)
    {c deleted : ℕ} {rightCost : ℕ} 
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (π : ↥places → Equiv.Perm (JetIndex d J₀ × G))
    (except : ↥places → BoundedFrequency d M → Finset G)
    (lift : ↥places → BoundedFrequency d M → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(rightCost:ℝ)))
    (hl : ∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(rightCost:ℝ)))
    (hd' : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ)+4*(rightCost:ℝ) ≤ R)
    (t₀ : Fin (total*s) × Bool),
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
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol)) := by
  filter_upwards [entry77MinorPackActual scale hj hd word,
    streamBoxModelFiberCorrected22 scale j d hj C z a₀ hz ha₀ hd e power hp] with i box run
  intro M R A N x J b β k J₀ G nb nz S hs idx P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  obtain ⟨hx,hx₀,hcard,hH,hmp,hsteps,hu,hsU,hwidth,hpack,hρ,hw,hl,hrows,hY,
    hr,hn,hrT,hT,hvol,ha,hscale⟩ := box S hs idx
  refine ⟨hx,hx₀,hcard,hH,hmp,hsteps,hu,hsU,hwidth,hpack,hρ,hw,hl,hrows,hY,?_⟩
  intro Ξ side tol K L₀ V _ _ _ _ _ size places op w χ ζ q pick c deleted rightCost corr π except lift
    hbad ht hlift hd' hc t₀ expand base Z mask repl letters polyL loss models r₁ hrank
  have hstage : 1 ≤ A := by
    have hA : (40:ℝ) ≤ A := hu
    have hA' : 40 ≤ A := by exact_mod_cast hA
    omega
  exact run (rightCost:=rightCost) (K:=K) (G:=G) (s:=total*s) (L₀:=L₀) (V:=V) (size:=size)
    (total:=total) (r:=r) (r₁:=r₁) P₀ places op w χ ζ q idx pick
    (smoothR_pos M) corr π except lift hbad ht hlift hd' hc hstage t₀
    T hr rfl hn hrT hT hx hx₀ hvol hcard ha hscale models hrank

#print axioms entry77MinorPackFiberCorrected22
end Q484.Katz

