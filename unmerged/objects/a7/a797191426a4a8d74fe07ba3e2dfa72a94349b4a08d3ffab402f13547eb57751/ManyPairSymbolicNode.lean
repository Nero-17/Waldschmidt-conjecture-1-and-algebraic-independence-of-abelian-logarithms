import Q484.JointCrystal.ManyPairSymbolicActive
import Q484.JointCrystal.ManyPairSymbolicW
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {S T G U L F : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L] [Field F]
  [Algebra L F] {d : ℕ}

theorem manyPairSymbolicNode (h : Fin d ≃ Q484.CrystalFull.Letter S) (lift : S × Fin 5 → T)
    (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    (τ : F →+* ℂ) (g₂ : Option S × Fin 2 → L)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (grid : G → Fin d → ℝ) (π : Equiv.Perm G)
    (ok : G → Prop) (V : G → Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    {Ω : Set (Fin d → ℝ)} {η radius B : ℝ} (hη : 0 < η) (hr : 0 ≤ radius)
    (hb : generatorBalls ((manyPairForms h A (fun _ => A)).manyChart E) Ω η radius B)
    (hv : ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ →
      GridManyValues τ (V y) (manyPairForms h A (fun _ => A)) E (fun j => (grid (π y) j : ℂ)))
    (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (node : T → ℕ) :
    let labels := fun _ : Option S × Fin 2 => Empty
    let M := manyBoxBasis h A (fun s => A * Q484.Crystal.fiveShears (fun j => (node (lift (s,j)) : ℂ)))
    ∀ u y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ → ∀ k : Fin d → ℕ,
      τ (eval (fun t => (node t : F)) (manyPairSymbolicJet (denom labels) (manyPairSymbolicW h lift F g₂)
        q (point (ok y) (V y)) u k)) =
        holoMultiDeriv (symbolDirections M) k
          (conjugatePolynomial τ (MvPolynomial.map (algebraMap L F) (q u)) ((manyPairForms h A (fun _ => A)).manyChart E))
          (fun j => (grid (π y) j : ℂ)) / ∏ j, ((k j).factorial : ℂ) := by
  let Y := fun (_ : Option S × Fin 2) (j : Empty) => (Empty.elim j : L)
  let x := fun t => (node t : L)
  obtain ⟨hx,hz,ht,hg⟩ := streamDirectionFrameModel h lift A ha x τ E
  have result := manyPairSymbolicActive τ g₂ Y (streamDirectionEvalFrame h lift x)
    (manyPairForms h A (fun _ => A)) E _ h₂ (fun _ j => Empty.elim j) hx hz ht hg grid π ok V hη hr hb hv
    q (manyPairSymbolicW h lift F g₂) _ (manyPairSymbolicW_eval h lift F g₂ x Y)
  simpa only [x,map_natCast] using result

#print axioms manyPairSymbolicNode
end Q484.JointCrystal
