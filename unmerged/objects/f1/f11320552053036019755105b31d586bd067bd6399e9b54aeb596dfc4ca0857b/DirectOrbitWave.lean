import Q484.MovingCompare.OrbitStream
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth Q484.Compression
open Real NumberField
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]


variable {X Ξ : Type} [Fintype X] [DecidableEq X]

structure DirectOrbitWave (F : Type) [Field F] [NumberField F] [Algebra F K]
    (u m degree : ℕ) (W R precision : ℝ) (Z : Ξ → Matrix X X K) where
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
      (waveIndices x).card * ρ ≤ r
  hrd : r ≤ 2^u
  hd : Fintype.card X ≤ 2^(u/2)
  hu : 1024 ≤ u
  hm : u^400 ≤ 2*u+2*M+1
  hP : (2*u+2*M+1)*u^3 ≤ P
  hx : 0 ≤ x
  hx' : (u:ℝ)^1203 ≤ x^3
  dataEquiv : Fin d ≃ sliceData H n N₀ l
  sizes : WordSize (n := n) (l := l) x Z digits W ((2:ℝ)^W)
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
  hlen : ∀ t z, (digits t z).length ≤ u

variable {u m degree : ℕ} {W R precision : ℝ}

private theorem orbitSiteEvent {event : (K ≃ₐ[F] K) → Prop} (i : ↥(badSet event)) : event i.val :=
  (Finset.mem_filter.mp i.property).2.2

private theorem emptyOrbitSite (i : ↥(badSet (fun _ : K ≃ₐ[F] K => False))) : False :=
  orbitSiteEvent i

def DirectOrbitWave.streamOfLetters (Z₀ : Ξ → Matrix X X K)
    (w : DirectOrbitWave F u m degree W R precision Z₀) :
    OrbitStream (fun _ : K ≃ₐ[F] K => False) u m degree W R precision where
  X := X
  Ξ := Ξ
  Z := Z₀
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
  ρ := w.ρ
  M := w.M
  P := w.P
  r := w.r
  E := w.E
  hE := w.hE
  he := w.he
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
  sizes := w.sizes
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
  cap := fun _ => 0
  v := fun i => (emptyOrbitSite i).elim
  height := precision
  hle := le_rfl
  hscale := w.hscale
  hlen := w.hlen
  hU₀ := fun i => (emptyOrbitSite i).elim
  hU := fun i => (emptyOrbitSite i).elim
  hV₀ := fun i => (emptyOrbitSite i).elim
  hV := fun i => (emptyOrbitSite i).elim
  hM₀ := fun i => (emptyOrbitSite i).elim
  hmatrix := fun i => (emptyOrbitSite i).elim
  hsize := fun i => (emptyOrbitSite i).elim
  herr := fun i => (emptyOrbitSite i).elim
  hrank := fun i => (emptyOrbitSite i).elim
  volume := fun i => (emptyOrbitSite i).elim

def DirectOrbitWave.stream (raw : Ξ → Matrix X X K) (U : Matrix X X K)
    (w : DirectOrbitWave F u m degree W R precision (fun z => raw z * U)) :
    OrbitStream (fun _ : K ≃ₐ[F] K => False) u m degree W R precision :=
  DirectOrbitWave.streamOfLetters (fun z => raw z * U) w

#print axioms DirectOrbitWave.streamOfLetters
#print axioms DirectOrbitWave.stream
end
end Q484.MovingCompare
