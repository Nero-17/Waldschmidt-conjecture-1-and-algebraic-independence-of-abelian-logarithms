import JJoinedAppSubPass
import Q484.Unnumbered.AppACommonN6
namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Filter Asymptotics Real
open scoped Classical
local notation "J₉" => Fin 3 × Fin 3

inductive ActualSubPass (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) (z : ℤ) : Prop where
  | mk
    {n N B : ℕ} [NeZero N] (e : Option κ ≃ J₉) (he : e none = (0,0))
    (W : Submodule ℚ (J₉ → ℚ)) (base : Module.Basis (Fin (n+1)) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) [T.FiniteIndex] (v : Module.Basis (Fin (n+1)) ℤ T)
    (hb : ∀ i j, ((v i).val.val j).natAbs ≤ B)
    (S : AddSubgroup (J₉ → ZMod N)) [Fintype S] (hm : S.index = m) (b : ℂ)
    (U : Matrix (Multiplicative (J₉ → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : J₉ => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (J₉ → ZMod N) ≃+ (J₉ → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hB : 0 < B)
    (large : (3 : ℝ)^9 < ((S.map g.toAddMonoidHom ⊔
      T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index : ℝ) / (B : ℝ)^(n+1))
    (hd : let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1
      Metric.infDist (WithLp.toLp 2 (fun i : J₉ => (sepZ (2*Real.pi*Complex.I) z -
        (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) : EuclideanSpace ℂ J₉)
        (complexSpace W : Set _) ≤ 1 / 2^m) :
      ActualSubPass κ m z

theorem actualSubPassExceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (D : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z →
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          ActualSubPass κ (m t) z ∨ Nonempty (EqualSideTest κ (m t) z H) ∨
          Nonempty (FWSideTest κ (m t) z H) ∨ Nonempty (FWDistanceTest κ (m t) z H)) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m,hm,hcop,h⟩ := appA_common_exceptional hp
  refine ⟨m,hm,hcop,?_⟩
  intro κ _ _ D grid passes _ hg he
  apply h κ D grid passes hg
  filter_upwards [he] with t ht
  intro z hz hpass
  have hcases := ht z hz hpass
  dsimp only at hcases ⊢
  rcases hcases with hw | other
  · left
    cases hw with
    | @mk n N B hn e he W base T hT v hb S enumS hm b U hU g M hg hB large hd =>
      exact actualSubPassMargin e he W base T v hb S hm b U hU g M hg hB large z hd
  · exact Or.inr other

#print axioms actualSubPassExceptional
end Q484.Tensor
