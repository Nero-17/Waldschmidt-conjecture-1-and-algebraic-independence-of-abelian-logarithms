import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankStandardParamCone

namespace Q484.Height
open Filter Topology
open scoped Classical
local instance picIdealPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {G F : Type} [Field F]

theorem picIdealConeSwap [TopologicalSpace F] (X Y Z : G → F) :
    rankConeTopology X Y Z = rankConeTopology X Z Y := by
  let e : (F × F × F) ≃ₜ (F × F × F) :=
    (Homeomorph.refl F).prodCongr (Homeomorph.prodComm F F)
  let r := fun a : G × Fˣ =>
    ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)
  have he : TopologicalSpace.induced (e ∘ r) inferInstance =
      TopologicalSpace.induced r inferInstance := by
    rw [← induced_compose, ← e.isInducing.eq_induced]
  exact congrArg (TopologicalSpace.coinduced (Prod.fst : G × Fˣ → G)) he.symm

noncomputable def picIdealPair (X Y Z S T : G → F) (z : G × G) (i : Bool × Bool) : F :=
  if i.1 then (if i.2 then X z.1 / Y z.1 else Z z.1 / Y z.1)
  else (if i.2 then X z.2 / S z.2 else T z.2 / S z.2)

variable [Add G]

def PicIdealAddChart (X Y Z S T A B : G → F) (a b : G) : Prop :=
  let v := picIdealPair X Y Z S T
  Y a ≠ 0 ∧ S b ≠ 0 ∧ ∃ D U V : MvPolynomial (Bool × Bool) F,
    MvPolynomial.eval (v (a,b)) D ≠ 0 ∧
    ∀ z : G × G, Y z.1 ≠ 0 → S z.2 ≠ 0 → MvPolynomial.eval (v z) D ≠ 0 →
      A (z.1 + z.2) ≠ 0 ∧
      X (z.1 + z.2) / A (z.1 + z.2) = MvPolynomial.eval (v z) U / MvPolynomial.eval (v z) D ∧
      B (z.1 + z.2) / A (z.1 + z.2) = MvPolynomial.eval (v z) V / MvPolynomial.eval (v z) D

theorem picIdealChartAdd [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    [TopologicalSpace G] (X Y Z S T A B : G → F) (a b : G)
    (h₁ : ‹TopologicalSpace G› = rankConeTopology X Y Z)
    (h₂ : ‹TopologicalSpace G› = rankConeTopology X S T)
    (h₃ : ‹TopologicalSpace G› = rankConeTopology X A B)
    (h : PicIdealAddChart X Y Z S T A B a b) :
    ContinuousAt (fun z : G × G => z.1 + z.2) (a,b) := by
  obtain ⟨ha,hb,D,U,V,hn,eq⟩ := h
  obtain ⟨ca,xa,za⟩ := rankConeChart X Y Z h₁ a ha
  obtain ⟨cb,xb,zb⟩ := rankConeChart X S T h₂ b hb
  let v := picIdealPair X Y Z S T
  have f : Tendsto (Prod.fst : G × G → G) (𝓝 (a,b)) (𝓝 a) := continuous_fst.tendsto _
  have g : Tendsto (Prod.snd : G × G → G) (𝓝 (a,b)) (𝓝 b) := continuous_snd.tendsto _
  have cv (i : Bool × Bool) : ContinuousAt (fun z => v z i) (a,b) := by
    rcases i with ⟨i,j⟩
    cases i <;> cases j
    · exact zb.tendsto.comp g
    · exact xb.tendsto.comp g
    · exact za.tendsto.comp f
    · exact xa.tendsto.comp f
  have cp (P : MvPolynomial (Bool × Bool) F) :
      ContinuousAt (fun z => MvPolynomial.eval (v z) P) (a,b) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact continuousAt_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (cv i)
  have law := (f.eventually ca).and ((g.eventually cb).and ((cp D).eventually_ne hn))
  have center := eq (a,b) ha hb hn
  apply rankConeConverge X A B h₃ (a+b) center.1 (fun z : G × G => z.1 + z.2)
  · exact law.mono fun z hz => (eq z hz.1 hz.2.1 hz.2.2).1
  · rw [center.2.1]
    exact ((cp U).div (cp D) hn).tendsto.congr'
      (law.mono fun z hz => (eq z hz.1 hz.2.1 hz.2.2).2.1.symm)
  · rw [center.2.2]
    exact ((cp V).div (cp D) hn).tendsto.congr'
      (law.mono fun z hz => (eq z hz.1 hz.2.1 hz.2.2).2.2.symm)

#print axioms picIdealChartAdd
#print axioms picIdealConeSwap
end Q484.Height

