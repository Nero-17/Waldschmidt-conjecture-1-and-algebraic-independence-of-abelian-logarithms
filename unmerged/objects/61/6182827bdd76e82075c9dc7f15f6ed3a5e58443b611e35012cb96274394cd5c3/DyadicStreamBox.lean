import Q484.NodeVary.Frequency
import Q484.NodeVary.Bounds
import Q484.NodeVary.Transport
import Q484.Upper.MovingPhysicalModel
import Q484.Upper.BoxMovingFamily
import Q484.Upper.BoxMovingFiber
import Q484.Upper.NodeMovingResolve
import Q484.Upper.BoxWideNode
import Q484.Upper.BoxWideResolution
import Q484.Upper.BoxScaleVary
import Q484.Upper.ResolvedCard
import Q484.Upper.ResolvedScales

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
theorem streamBoxFiber {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
    (Z : ↥places → (V → Fin size) → Ξ → Matrix X X K)
    (t₀ : Fin s × Bool)
    {total r : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let a := uniformActive (N^total) r V₀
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
    ∀ {r₁ : ℕ}, r₁ ≤ Fintype.card X/(2*A^500) →
    ∀ v : ↥places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ),
    OrbitFiber (m₂:=M) (Z v node)
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [boxMovingFiber scale j d hj C z a₀ hz ha₀ hd e power hp,
    scale.D_top.eventually (eventually_ge_atTop 1)] with i run hD
  intro M R A N x J b β k J₀ K _ _ G _ _ _ _ _ P₀ _ _ s
  intro P₁ W₀ W full X Ξ Y V₀ side tol L₀ V _ _ _ size places Z t₀
  intro total r T hr hsel hn hrT hT hx hx₀ a hs hcard hsize hscale models
  intro r' hr' v₀ node φ
  obtain ⟨ι,inst,hw⟩ := models v₀ node φ
  letI : Fintype ι := inst
  obtain ⟨n₀,A',enum,B',r₀,Sg,B,L,direction,u,Wmax,hn₀,hdim,hBA,
    hdir,hLB,hB,hL,hu,ht,hW,model,hi,hprod⟩ := hw
  have hf := frequency Sg (ColumnMap N A').range
  obtain ⟨hv,hq⟩ := bounds Sg (ColumnMap N A').range A' B' enum hBA
    (by exact_mod_cast hD : (1:ℝ) ≤ deg i) (by positivity : 0 ≤ 2*a₀*j) hi hprod
  exact run n₀ hn₀ hdim Sg A' enum P₀ B' hBA φ.toRingHom (Z v₀ node) r₀ B L direction u
    hdir hLB hB hL hv hq hu ht t₀ Wmax hW model hi hf T hr hsel hn hrT hT hprod hx hx₀ hs hcard hsize hr' hscale

end Q484.NodeVary
#print axioms Q484.NodeVary.streamBoxFiber




