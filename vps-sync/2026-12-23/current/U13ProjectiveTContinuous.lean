import Q484.HeightFull.RankAnalyticLift
import Q484.Height.BernardiProjectiveT

namespace Q484.Height
open Filter Topology
open scoped Classical
local instance u13TPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private theorem u13ConeQuotient {G F : Type} [Zero G] [TopologicalSpace G]
    [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    (X Y Z : G → F) (top : ‹TopologicalSpace G› = rankConeTopology X Y Z)
    (hx : X 0 = 0) (hy : Y 0 ≠ 0) (hz : Z 0 = 0)
    (a b : F) (two : (2 : F) ≠ 0) :
    ∃ O : Set G, IsOpen O ∧ 0 ∈ O ∧ ∀ P ∈ O,
      ContinuousAt (fun A => -(X A / Y A) /
        (1 + (a * (X A / Y A) + b * (Z A / Y A)) / 2)) P := by
  let D := fun A => 1 + (a * (X A / Y A) + b * (Z A / Y A)) / 2
  have cd (P : G) (hp : Y P ≠ 0) : ContinuousAt D P := by
    obtain ⟨_,cx,cz⟩ := rankConeChart X Y Z top P hp
    have c (v : F) : ContinuousAt (fun _ : G => v) P := continuousAt_const
    exact (c 1).add ((((c a).mul cx).add ((c b).mul cz)).div (c 2) two)
  have d0 : D 0 ≠ 0 := by simp [D,hx,hz]
  have common : {A | Y A ≠ 0 ∧ D A ≠ 0} ∈ 𝓝 (0 : G) :=
    (rankConeChart X Y Z top 0 hy).1.and ((cd 0 hy).eventually_ne d0)
  obtain ⟨O,sub,op,z⟩ := mem_nhds_iff.mp common
  refine ⟨O,op,z,?_⟩
  intro P hp
  have h : Y P ≠ 0 ∧ D P ≠ 0 := sub hp
  exact (rankConeChart X Y Z top P h.1).2.1.neg.div (cd P h.1) h.2

theorem u13_projective_t_continuous (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (_hW : W.Δ ≠ 0) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let T := fun P : bernardiFibre W p =>
      bernardiProjectiveT W p.val (bernardiActualX W p.val P) (bernardiActualY W p.val P)
    ∃ O : Set (bernardiFibre W p), IsOpen O ∧ 0 ∈ O ∧ ∀ P ∈ O, ContinuousAt T P := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let X : bernardiFibre W p → ℚ_[p.val] := bernardiActualX W p.val
  let y : bernardiFibre W p → ℚ_[p.val] := bernardiActualY W p.val
  let Y := fun A : bernardiFibre W p => if A = 0 then 1 else y A
  let Z := fun A : bernardiFibre W p => if A = 0 then (0 : ℚ_[p.val]) else 1
  have hx : X 0 = 0 := rfl
  have hy : y 0 = 0 := rfl
  have eq : (fun A => bernardiProjectiveT W p.val (X A) (y A)) =
      (fun A => -(X A / Y A) /
        (1 + ((W.a₁ : ℚ_[p.val]) * (X A / Y A) + (W.a₃ : ℚ_[p.val]) * (Z A / Y A)) / 2)) := by
    funext A
    by_cases h : A = 0
    · subst A
      simp [bernardiProjectiveT,hx,hy]
    · simp only [bernardiProjectiveT,Y,Z,if_neg h,one_div]
  change ∃ O : Set (bernardiFibre W p), IsOpen O ∧ 0 ∈ O ∧ ∀ P ∈ O,
    ContinuousAt (fun A => bernardiProjectiveT W p.val (X A) (y A)) P
  rw [eq]
  exact u13ConeQuotient X Y Z rfl hx (by simp [Y]) (by simp [Z])
    W.a₁ W.a₃ (by norm_num)

#print axioms u13_projective_t_continuous
end Q484.Height
