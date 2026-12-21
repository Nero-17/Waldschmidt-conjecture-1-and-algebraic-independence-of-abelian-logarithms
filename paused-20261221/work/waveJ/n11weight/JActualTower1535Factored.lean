import JActualTower1512LocalTest
namespace Q484.OnePlaceFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

private theorem tower1535Factor {I : Type} [Fintype I] {r : ℕ}
    (U V m Z E : Matrix I I ℂ)
    (A : Matrix I (Fin r) ℂ) (B : Matrix (Fin r) I ℂ)
    {bound eps : ℝ}
    (hZ : ∀ i j, Z i j = (U * m * V) i j + (∑ k, A i k * B k j) + E i j)
    (hr : (r : ℝ) ≤ bound) (hE : ∀ i j, ‖E i j‖ ≤ eps) :
    ∃ L E' : Matrix I I ℂ, Z - U * m * V = L + E' ∧
      (L.rank : ℝ) ≤ bound ∧ ∀ i j, ‖E' i j‖ ≤ eps := by
  refine ⟨A * B, E, ?_, ?_, hE⟩
  · apply Matrix.ext
    intro i j
    have hAB : (A * B) i j = ∑ k, A i k * B k j := Matrix.mul_apply
    rw [Matrix.sub_apply, Matrix.add_apply, hZ, hAB]
    ring
  · have hn : (A * B).rank ≤ r := by
      simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    exact (show ((A * B).rank : ℝ) ≤ (r : ℝ) by exact_mod_cast hn).trans hr

def Tower1535FactoredNodes (k₁ d r m : ℕ) (D η E z initial : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ) : Prop :=
    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {Ξ G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (S : AddSubgroup ((α → Fin d) → ZMod N))
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let cap := (2:ℝ)^(Q*R₁^z)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (Z : Ξ → Matrix X X ℂ)
    (hindex : S.index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S D η W)
    (hdist : Metric.infDist (WithLp.toLp 2 (globalFullTransform M₀ h))
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (qG r) p j - singleFreq (qG r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (qG (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (qG (reg l))
      ∃ (Z₀ E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
        (q : ℕ) (A : Matrix (JetIndex d J₀ × G) (Fin q) ℂ)
        (B' : Matrix (Fin q) (JetIndex d J₀ × G) ℂ),
      Z l = originalShift T₁ Y₁ (reg l) Z₀ ∧
      (∀ i j, Z₀ i j = (U * mat l * V) i j + (∑ k, A i k * B' k j) + E₀ i j) ∧
      (q:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (right : ∀ l, ¬ shift l →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    ∀ (F : Type) [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ)
    (sample : SliceArray H₀ total N steps F)
    (terms : Fin (total*steps) × Bool → List (ℂ × List Ξ))
    (corr : Fin (total*steps) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H₀ total N steps) X ℂ)
    (input : Matrix X (sliceEndpoint H₀ total N steps) ℂ)
    (read : ∀ i j, σ (sample i j) = sliceMatrix (fun t => station Z (terms t) + corr t) word out input i j)
    (hterms : ∀ t, ((terms t).length : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hcoef : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ cap)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ cap)
    (ho : ∀ x y, ‖out x y‖ ≤ cap) (hi : ∀ x y, ‖input x y‖ ≤ cap)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ cap)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    SinglePresented k₁ d r m D η E z initial target power K C (sample.map σ)

theorem tower1535FactoredTest (k₁ d r m : ℕ) (D η E z initial : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ) :
    Tower1535FactoredNodes k₁ d r m D η E z initial target power K C := by
  unfold Tower1535FactoredNodes
  intro R₁ α a₀ n J J₀ N count β k Ξ G instG finG decG neN nonβ S s P Q x cap W₀ P₁ F₁ I₁ Y₁ T₁ X
    Z hindex shift reg M₀ D' hDM h W hw hdist hdir hM hD e B hB qG hqG χ hχ enum
    hside l₀ hsign Cell cell mat hdiam hcell hmat left right H₀ total steps F fld char σ sample
    terms corr out input read hterms hlen hcoef hc ho hi hZ hcorr
  have raw : Tower1512RawNodes k₁ d r m D η E z initial target power K C :=
    @tower1512LocalTest k₁ d r m D η E z initial target power K C
  unfold Tower1512RawNodes at raw
  refine @raw Ξ G instG finG decG neN nonβ S s Z hindex shift reg M₀ D' hDM h W hw hdist hdir hM hD
    e B hB qG hqG χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat ?_ right
    F fld char σ sample terms corr out input read hterms hlen hcoef hc ho hi hZ hcorr
  intro l hl U V
  obtain ⟨Z₀,E₀,q,A,B',hz,he,hq,herr⟩ := left l hl
  obtain ⟨L,E',hdecomp,hrank,herror⟩ := tower1535Factor U V (mat l) Z₀ E₀ A B' he hq herr
  exact ⟨Z₀,L,E',hz,hdecomp,hrank,herror⟩

#print axioms tower1535FactoredTest
end Q484.OnePlaceFull
