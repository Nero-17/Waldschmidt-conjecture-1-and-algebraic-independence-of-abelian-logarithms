import Q484.OneEquation.GridSupply
import Q484.Scales.PrimeWindow
import Q484.Stopping.PrimeSupply
namespace Q484.OneEquation
open Q484.CompareFull
open scoped Matrix
open Q484.TraceNext Q484.OnePlaceFull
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
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
theorem GridSupply.seedIndex (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (b₀ cGrid : ℝ) (a c₀ : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)))
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (bound : ℕ)
    (supply : GridSupply L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
      b₀ cGrid a c₀ u T A C i₀ S matrix tangent tensor bound)
    : S.index = M i₀ := by
  apply supply (S.index = M i₀)
  intro m N β R J₀ J slots P₁ full W₀ nz nb G K _ _ _ _ _ _ _
    σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B b hB hB' hb hb' hU hV hd₀ ha₀ left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz d₁ hfield fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight poly deg htensor hbudget grid hinj hdegree degree point hZ he tens h₁ left₁ htrue hd₁ ha₁ hsample hgrid hext node
  exact hindex

theorem n13SeedWindow {ι : Type} [Fintype ι] (bad : ι → ℕ)
    (m Λ w y p : ℕ) (hΛ : 0 < Λ) (hm : max (2*y) p * Λ^w ≤ m)
    (hlarge : 512 ≤ m / Λ^w)
    (hb : let n := m / Λ^w
          n * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^Fintype.card ι) ≤ 4^n) :
    ∃ q : ℕ, q.Prime ∧ (∀ i, q ≠ bad i) ∧ 2*y < q ∧ p < q ∧
      m ≤ q * Λ^w ∧ q * Λ^w ≤ 2*m := by
  classical
  let n := m / Λ^w
  let primes := (Finset.Ioc n (2*n)).filter Nat.Prime
  have plentiful : Fintype.card ι < primes.card :=
    Q484.Stopping.dyadic_supply n (Fintype.card ι) hlarge hb
  have outside : ¬ primes ⊆ Finset.univ.image bad := by
    intro h
    exact (not_le_of_gt plentiful) ((Finset.card_le_card h).trans
      (Finset.card_image_le.trans (le_of_eq Finset.card_univ)))
  have witness : ∃ q ∈ primes, q ∉ Finset.univ.image bad := by
    by_contra! hn
    exact outside (fun q hq => hn q hq)
  obtain ⟨q,hq,hbad⟩ := witness
  obtain ⟨hwin,hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hwin
  obtain ⟨_,hy,hp,hl,hh⟩ := primeWindow_pow (w := w) hΛ rfl hm lo hi
  exact ⟨q,hprime,fun i he => hbad (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩),
    hy,hp,hl,hh⟩
theorem GridSupply.fixedSeed (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (b₀ cGrid : ℝ) (a c₀ : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)))
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (bound : ℕ)
    (supply : GridSupply L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
      b₀ cGrid a c₀ u T A C i₀ S matrix tangent tensor bound)
    (q Λ w : ℕ) (level : M i₀ = q * Λ^w) : S.index = q * Λ^w :=
  (GridSupply.seedIndex L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
    b₀ cGrid a c₀ u T A C i₀ S matrix tangent tensor bound supply).trans level
end Q484.OneEquation
