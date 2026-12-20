import Q484.SignedFull.DirectRawOrbitWave
namespace Q484.MovingCompare
open Q484.Tensor Q484.Smooth Q484.Compression Q484.Quant Q484.Spectral Q484.Criterion Q484.Upper Q484.Readout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
variable {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K] [NumberField K]

theorem single_word_rank (Z Z' : Ξ → Matrix X X K) (l : List Ξ) {B : ℝ}
    (hr : ∀ z, ((Z z - Z' z).rank:ℝ) ≤ B) :
    (((l.map Z).prod - (l.map Z').prod).rank:ℝ) ≤ (l.length:ℝ)*B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    let A := (l.map Z).prod
    let C := (l.map Z').prod
    have h : Z a * A - Z' a * C = Z a * (A-C) + (Z a-Z' a) * C := by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      abel
    rw [h,add_mul,one_mul]
    refine le_trans (Nat.cast_le.mpr (rankSumBound _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)).trans ih)
      ((Nat.cast_le.mpr (Matrix.rank_mul_le_left _ _)).trans (hr a))

theorem single_wave_correct {T : Type} (τ : K →ₐ[ℚ] ℂ) (Z : Ξ → Matrix X X K) (Z' : Ξ → Matrix X X K)
    (digits : T → ℤ → List Ξ) (good : T → ℤ → Prop)
    (target E : T → ℤ → Matrix X X ℂ) {ρ δ R : ℝ} {c u : ℕ}
    (hr : 0 < R) (hU : ∀ z, ((Z z-Z' z).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2 * (c:ℝ)))
    (hlen : ∀ a j, (digits a j).length ≤ u)
    (hE : ∀ a j, good a j → ((target a j - E a j).rank : ℝ) ≤ ρ)
    (he : ∀ a j, good a j → ∀ i k, ‖E a j i k - τ (((digits a j).map Z).prod i k)‖ ≤ δ) :
    ∃ E' : T → ℤ → Matrix X X ℂ,
      (∀ a j, good a j → ((target a j - E' a j).rank : ℝ) ≤
        ρ + u * ((Fintype.card X : ℝ) * (2 * (c:ℝ)) / R^31)) ∧
      ∀ a j, good a j → ∀ i k,
        ‖E' a j i k - τ (((digits a j).map Z').prod i k)‖ ≤ δ := by
  let Δ := fun a j => (((digits a j).map Z).prod -
    ((digits a j).map Z').prod).map τ.toRingHom
  refine ⟨fun a j => E a j - Δ a j,?_,?_⟩
  · intro a j hj
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    have h := single_word_rank Z Z' (digits a j) (fun z =>
      (le_div_iff₀ (by positivity : 0 < R^31)).mpr (hU z))
    refine le_trans (Nat.cast_le.mpr (rankSumBound _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (hE a j hj) ((Nat.cast_le.mpr (mapped_rank_le _ τ.toRingHom)).trans
      (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen a j)) (by positivity))))
  · intro a j hj i k
    simp only [Δ,Matrix.sub_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub]
    convert he a j hj i k using 2
    abel

variable {F : Type} [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
variable {u m degree c len : ℕ} {W R precision R₀ : ℝ}
def RawOrbitWave.correctLetters (raw : Ξ → Matrix X X K) (Z' : Ξ → Matrix X X K)
    (w : RawOrbitWave F u m degree c len W R precision R₀ raw)
    (hr : 0 < R₀)
    (hU : ∀ z, ((raw z-Z' z).rank : ℝ) * R₀^31 ≤ (Fintype.card X : ℝ) * (2 * (c:ℝ)))
    (sizes : WordSize (n:=w.n) (l:=w.l) w.x Z' w.digits W ((2:ℝ)^W)) :
    DirectOrbitWave F u m degree W R precision Z' := by
  let good := fun (a : Fin (w.n*w.l) × Bool) (j : ℤ) =>
    |j| ≤ (2 : ℤ)^(waveBit a) * ⌊w.x^3/2⌋₊
  let target := fun (a : Fin (w.n*w.l) × Bool) (j : ℤ) =>
    distinguishedLift w.e (fullWaveTerm w.f w.A w.D a j)
  have hc := single_wave_correct (ρ:=w.ρ) (δ:=w.δ) (u:=len) w.τ raw Z' w.digits good target w.E hr hU w.hlen w.hE w.he
  let E₁ := Classical.choose hc
  have hE₁ := (Classical.choose_spec hc).1
  have he₁ := (Classical.choose_spec hc).2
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

#print axioms RawOrbitWave.correctLetters
end
end Q484.MovingCompare
