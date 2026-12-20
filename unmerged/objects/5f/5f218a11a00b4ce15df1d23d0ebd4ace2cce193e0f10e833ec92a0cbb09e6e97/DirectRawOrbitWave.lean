import Q484.SignedFull.DirectMeasuredBudget
import Q484.HeightFull.DirectWaveCorrect
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth Q484.Compression
open Real NumberField
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]


variable {X Ξ : Type} [Fintype X] [DecidableEq X]

structure RawOrbitWave (F : Type) [Field F] [NumberField F] [Algebra F K]
    (u m degree c len : ℕ) (W R precision R₀ : ℝ) (Z : Ξ → Matrix X X K) where
  H : ℕ
  n : ℕ
  l : ℕ
  N₀ : ℕ
  [nz : NeZero N₀]
  [nonempty : Nonempty (sliceData H n N₀ l)]

  Λ : Type
  F₀ : Type
  [fy : Fintype Λ]
  [dy : DecidableEq Λ]
  [ff : Fintype F₀]
  [df : DecidableEq F₀]
  d : ℕ
  τ : K →ₐ[ℚ] ℂ
  ii : F
  hii : τ (algebraMap F K ii) = Complex.I
  e : X ≃ Fin H × Λ
  f : (Fin n → Fin N₀) ↪ F₀
  A : Matrix Λ F₀ ℂ
  D : Matrix F₀ Λ ℂ
  bound : ℝ
  hda : D * A = 1
  hA : ∀ i j, ‖A i j‖ ≤ bound
  hD : ∀ i j, ‖D i j‖ ≤ bound
  x : ℝ
  digits : Fin (n*l) × Bool → ℤ → List Ξ
  δ : ℝ
  ρ : ℝ
  M : ℕ
  P : ℕ
  r : ℕ
  E : Fin (n*l) × Bool → ℤ → Matrix X X ℂ
  hE : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ((distinguishedLift e (fullWaveTerm f A D a j) - E a j).rank : ℝ) ≤ ρ
  he : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ i k, ‖E a j i k - τ (((digits a j).map Z).prod i k)‖ ≤ δ
  hM : (N₀ : ℝ)^n * bound ≤ 2^M
  hshift : ∀ a : Fin (n*l) × Bool,
    H * ((8 * (1/x) * N₀ + 4 * (2 : ℝ)^(waveBit a)) * (N₀ : ℝ)^(n-1)) +
      (waveIndices x).card * (ρ + len * ((Fintype.card X : ℝ) * (2 * (c:ℝ)) / R₀^31)) ≤ r
  hrd : r ≤ 2^u
  hd : Fintype.card X ≤ 2^(u/2)
  hu : 1024 ≤ u
  hm : u^400 ≤ 2*u+2*M+1
  hP : (2*u+2*M+1)*u^3 ≤ P
  hx : 0 ≤ x
  hx' : (u:ℝ)^1203 ≤ x^3
  dataEquiv : Fin d ≃ sliceData H n N₀ l
  hδ : 0 ≤ δ
  hs : 0 < n*l
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  hW : (u:ℝ)+2 ≤ W
  hR : 128*(u:ℝ) ≤ R
  hprec : 200*(u:ℝ)*(W*R) ≤ precision
  hMW : (M:ℝ) ≤ W
  hPW : (P:ℝ) ≤ W
  hε : δ ≤ 1 / (2:ℝ)^(P+u+2)
  hwave : (waveIndices x).card ≤ 2^u
  hscale : (u : ℝ)^400*(W*R+precision+1) ≤ (2 : ℝ)^u
  hlen : ∀ t z, (digits t z).length ≤ len
  hlen_u : len ≤ u

variable {u m degree : ℕ} {W R precision : ℝ}

attribute [instance] RawOrbitWave.nz RawOrbitWave.nonempty RawOrbitWave.fy RawOrbitWave.dy RawOrbitWave.ff RawOrbitWave.df

variable {c len : ℕ} {R₀ arch : ℝ}
open Q484.Local

def RawOrbitWave.correct (raw : Ξ → Matrix X X K) (U : Matrix X X K)
    (w : RawOrbitWave F u m degree c len W R precision R₀ raw)
    (hr : 0 < R₀)
    (hU : ((1-U).rank : ℝ) * R₀^31 ≤ (Fintype.card X : ℝ) * (2 * (c:ℝ)))
    (ha : 0 ≤ arch)
    (hw : (len:ℝ)*((u:ℝ)+arch+1) ≤ W)
    (hall : ∀ (σ : K →+* ℂ) z i j, ‖σ ((raw z * U) i j)‖ ≤ (2:ℝ)^arch)
    (env : jointEnvelope (fun z => ∃ a i j, (raw a * U) i j = z) (arch * Real.log 2)) :
    DirectOrbitWave F u m degree W R precision (fun z => raw z * U) := by
  let good := fun (a : Fin (w.n*w.l) × Bool) (j : ℤ) =>
    |j| ≤ (2 : ℤ)^(waveBit a) * ⌊w.x^3/2⌋₊
  let target := fun (a : Fin (w.n*w.l) × Bool) (j : ℤ) =>
    distinguishedLift w.e (fullWaveTerm w.f w.A w.D a j)
  have hc := directWaveCorrect (ρ:=w.ρ) (δ:=w.δ) (u:=len) w.τ raw U w.digits good target w.E hr hU w.hlen w.hE w.he
  let E₁ := Classical.choose hc
  have hE₁ := (Classical.choose_spec hc).1
  have he₁ := (Classical.choose_spec hc).2
  have hcost : (len:ℝ)*(arch * Real.log 2) ≤ W*Real.log 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (show arch ≤ (u:ℝ)+arch+1 by linarith [Nat.cast_nonneg (α:=ℝ) u])
      (Nat.cast_nonneg len)).trans hw) (Real.log_nonneg (by norm_num))
  let sizes := Classical.choice (measured_word_size w.x (fun z => raw z * U) w.digits
    env hall w.hlen hcost (measured_word_budget w.hd ha hw))
  exact {
    H := w.H
    n := w.n
    l := w.l
    N₀ := w.N₀
    nz := w.nz
    nonempty := w.nonempty
    Λ := w.Λ
    F₀ := w.F₀
    fy := w.fy
    dy := w.dy
    ff := w.ff
    df := w.df
    d := w.d
    τ := w.τ
    ii := w.ii
    hii := w.hii
    e := w.e
    f := w.f
    A := w.A
    D := w.D
    bound := w.bound
    hda := w.hda
    hA := w.hA
    hD := w.hD
    x := w.x
    digits := w.digits
    δ := w.δ
    ρ := w.ρ + len * ((Fintype.card X : ℝ) * (2 * (c:ℝ)) / R₀^31)
    M := w.M
    P := w.P
    r := w.r
    E := E₁
    hE := hE₁
    he := he₁
    hM := w.hM
    hshift := w.hshift
    hrd := w.hrd
    hd := w.hd
    hu := w.hu
    hm := w.hm
    hP := w.hP
    hx := w.hx
    hx' := w.hx'
    dataEquiv := w.dataEquiv
    sizes := sizes
    hδ := w.hδ
    hs := w.hs
    hK := w.hK
    hdisc := w.hdisc
    hW := w.hW
    hR := w.hR
    hprec := w.hprec
    hMW := w.hMW
    hPW := w.hPW
    hε := w.hε
    hwave := w.hwave
    hscale := w.hscale
    hlen := fun t z => (w.hlen t z).trans w.hlen_u }

#print axioms RawOrbitWave.correct
end
end Q484.MovingCompare
