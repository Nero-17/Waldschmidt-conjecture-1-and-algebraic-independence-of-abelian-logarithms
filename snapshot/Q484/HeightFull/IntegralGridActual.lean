import Q484.HeightFull.IntegralGridSlice

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Readout Q484.Tensor Q484.Smooth NumberField

theorem integral_grid_actual {F X Y T U W I J : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r : ℕ) (raw : U → Matrix X X F)
    (digits : T → ℤ → List U) (u : T → ℕ → ℤ)
    (w : T → ℕ → F) (c : T → Matrix X X F) (S : Finset ℕ)
    (words : W → List T) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {D : Ideal (𝓞 F)} {d : 𝓞 F} {p dw dc dout din b n : ℕ}
    (hd : d ∈ D) (hraw : ∀ q i j, IdealClears D (raw q i j))
    (hp : ∀ t z, (digits t z).length ≤ p) (hn : ∀ l, (words l).length ≤ n)
    (hdw : dw ∣ b) (hdc : dc ∣ b) (ho : dout ∣ b) (hi : din ∣ b)
    (hw : ∀ t j, j ∈ S → ∃ k : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F k)
    (hc : ∀ t i j, ∃ k : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F k)
    (hout : ∀ v i j, ∃ k : 𝓞 F, (dout : F) * out v i j = algebraMap (𝓞 F) F k)
    (hin : ∀ i j, ∃ k : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F k) :
    let ops := fun t => (∑ k ∈ S, w t k • ((digits t (u t k)).map raw).prod) + c t
    let z := (b : F) * (((b : F) * algebraMap (𝓞 F) F d ^ p) ^ n * b)
    ∀ M i j, (z • sliceMatrix ops words (directionEndpoint r out) input) i j ∈ nodeRing F M := by
  intro ops z M i j
  have hq : (b : F) * algebraMap (𝓞 F) F d ^ p ∈ nodeRing F M := by
    simpa using nodeRing_mem F M ((b : 𝓞 F) * d ^ p)
  exact integral_grid_slice r ops words out input _ M hout hin ho hi hq
    (integral_grid_sample raw digits u w c S hd hraw hp hdw hdc hw hc M) hn i j

#print axioms integral_grid_actual
end Q484.HeightGrid
