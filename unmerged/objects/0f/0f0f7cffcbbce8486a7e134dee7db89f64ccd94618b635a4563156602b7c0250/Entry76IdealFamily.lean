import Q484.Katz.Entry76Plain
import Q484.Katz.Entry76Disc
import Q484.Katz.Entry76Geometry
import Q484.Katz.Entry76Actual

namespace Q484.Katz.ModelData
open Q484.Crystal Q484.JointCrystal WeierstrassCurve

section
variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed F]
  (G : ModelData F K)

def entry76Ideals : Prop := ∀ x y, G.family.admissible x y →
  ∃ t d : F, entry75PlainStatement F (G.frobenius (shortModel x y)).transpose t d

theorem entry76_ideal_orbit (ideals : G.entry76Ideals) (x y : K)
    (ha : G.family.admissible x y) : KatzOrbit F (G.frobenius (shortModel x y)) := by
  obtain ⟨_,_,h⟩ := ideals x y ha
  exact (entry76_plain_transpose h).1

variable [IsUltrametricDist K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed F]

theorem entry76_ideal_short (hf : G.formula)
    (ideals : G.entry76Ideals) {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (ho : G.ordinary (shortModel x y)) (hn : scalars (shortModel x y)) :
    independentValues F (G.frobenius (shortModel x y)) (G.value (shortModel x y)) := by
  letI := ho.1
  have hd := (shortModel x y).isUnit_Δ
  rw [shortModel_delta,isUnit_iff_ne_zero] at hd
  have ha : G.family.admissible x y := ⟨hd,hx,hy,ho,(G.scalar_iff _ _).mpr hn⟩
  obtain ⟨t,d,h⟩ := ideals x y ha
  obtain ⟨gen,ht,hd'⟩ := entry76_plain_transpose h
  obtain ⟨u,⟨hu,root,_⟩,_⟩ := (matrix_ordinary_trace_iff ho.2.2.1).mp ho.2.2.2
  obtain ⟨a,he⟩ := descend_root t d u
    (by rw [← ht,← hd']; exact root)
  obtain ⟨b,hb,hne,roots⟩ := katz_roots a _ _ ht.symm hd'.symm (by rw [he]; exact root)
    (matrix_ordinary_sep ho.2.2.1 ho.2.2.2)
  let c := fun i => (algebraMap F K (b i) - G.frobenius (shortModel x y) 1 1) /
    G.frobenius (shortModel x y) 1 0
  have eig : ∀ i, KatzEigen (G.frobenius (shortModel x y)) (algebraMap F K (b i)) (c i) :=
    fun i => katz_eigen_of_root gen (roots i)
  have unit : ‖algebraMap F K (b 0)‖ = 1 := by rw [hb,he,hu]
  have hv : 12 * c 0 = G.value (shortModel x y) := by
    have h := unitCoordinate_unique ho.2.2.1 (hf x y hx hy ho) ⟨_,unit,eig 0⟩
    rw [div_eq_iff (by norm_num : (12:K) ≠ 0),mul_comm] at h
    exact h.symm
  exact ⟨katz_value_of_orbit gen b hne c eig hv,b,c,unit,hne,hv,katz_independent gen b hne,eig⟩

end

section
open scoped Classical
open WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime]
variable (G : ModelData (algebraicClosure ℚ (PadicComplex p)) (PadicComplex p))

theorem entry76_ideal_family (hp : 5 ≤ p)
    (ideals : G.entry76Ideals) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex p) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))
    (sb810 : ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k →
      geometricIsogeny j k → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (sb86 : ¬ geometricIsogeny (0 : (PadicComplex p)) 1728 ∧ ¬ geometricIsogeny (1728 : (PadicComplex p)) 0) :
    (∀ (W : WeierstrassCurve (PadicComplex p)) [W.IsElliptic] (u : (PadicComplex p)ˣ),
      IsAlgebraic ℚ W.a₁ → IsAlgebraic ℚ W.a₂ → IsAlgebraic ℚ W.a₃ →
      IsAlgebraic ℚ W.a₄ → IsAlgebraic ℚ W.a₆ → IsAlgebraic ℚ (u : (PadicComplex p)) →
      (∀ (V : WeierstrassCurve (PadicComplex p)) [V.IsElliptic], V.j = W.j → G.ordinary V) →
      (∀ (V : WeierstrassCurve (PadicComplex p)) [V.IsElliptic], V.j = W.j →
        Function.Surjective (Int.cast : ℤ → R V)) →
      ∃ (e : VariableChange (PadicComplex p)) (x y : (PadicComplex p)), e.u = u ∧ e • W = shortModel x y ∧
        independentValues (K:=(PadicComplex p)) (algebraicClosure ℚ (PadicComplex p)) (G.frobenius (e • W)) (G.value (e • W))) ∧
    (∀ j : (PadicComplex p), G.family.zeroAt j ↔ G.ordinary (entry76Curve j) ∧ G.value (entry76Curve j) = 0) ∧
    (∀ j : (PadicComplex p), G.family.zeroAt j → j = 0 ∨ j = 1728 ∨ Transcendental ℚ j) ∧
    ∀ j k : (PadicComplex p), G.family.zeroAt j → G.family.zeroAt k → j ≠ k → ¬ geometricIsogeny j k :=
by
  letI : IsAlgClosed (algebraicClosure ℚ (PadicComplex p)) :=
    (IsAlgClosed.algebraicClosure_eq_bot_iff _ (PadicComplex p)).mp
      (algebraicClosure.algebraicClosure_eq_bot ℚ (PadicComplex p))
  have hf := G.entry76_formula hp formula
  have classify {j : (PadicComplex p)} (hz : G.family.zeroAt j) : j = 0 ∨ j = 1728 ∨ Transcendental ℚ j :=
    G.entry76_zero_classification hf (G.entry76_ideal_orbit ideals) R act
      (fun W _ => entry76_geometry W (act W) (geometry W)) sb83 hz
  refine ⟨?_,G.entry76_zeros,fun _ => classify,fun _ _ hj hk hne =>
    G.entry76_geometric_separation (fun {_} => classify) sb810 sb86 hj hk hne⟩
  intro W _ u h₁ h₂ h₃ h₄ h₆ hu ho hn
  obtain ⟨e,x,y,he,eq,hx,hy,_⟩ := normalize_algebraic W u h₁ h₂ h₃ h₄ h₆ hu
  refine ⟨e,x,y,he,eq,?_⟩
  have hj := variableChange_j W e
  have hs := scalars_of_end_ring (e • W) (act _) (entry76_geometry _ (act _) (geometry _)) (hn _ hj)
  rw [eq]
  exact G.entry76_ideal_short hf ideals hx hy (eq ▸ ho _ hj) (eq ▸ hs)

#print axioms entry76_ideal_family
end

open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 1800000
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_ideal_disc
    (ideals : G.entry76Ideals) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → Function.Surjective (Int.cast : ℤ → R W))

    (example77 : ∃! j : ℚ_[11], mohaDisc G.family j) :
    ∃! j : ℚ_[11], mohaDisc G.family j ∧ G.elevenZeroAt j ∧ Transcendental ℚ j :=
  G.entry76_disc (G.entry76_formula (by decide) formula) (G.entry76_ideal_orbit ideals)
    R act (fun W _ => entry76_geometry W (act W) (geometry W)) sb83 example77

#print axioms entry76_ideal_disc
end Q484.Katz.ModelData
