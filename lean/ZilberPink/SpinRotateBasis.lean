import ZilberPink.SpinRotateCenter
import ZilberPink.SpinRotateSpan
import ZilberPink.SpinRotateDensity

/-! A small spanning family of rational rotations whose short products fix moving lines. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Rotation

private theorem box_mul {T : Set (Mat 3)} {A B : Mat 3} (h : T ∈ 𝓝 (A*B)) :
    ∃ U ∈ 𝓝 A, ∃ V ∈ 𝓝 B, ∀ M ∈ U, ∀ N ∈ V, M*N ∈ T := by
  have hh : Continuous (fun t : Mat 3 × Mat 3 => t.1 * t.2) := continuous_fst.mul continuous_snd
  obtain ⟨U,hU,V,hV,he⟩ := mem_nhds_prod_iff.mp ((hh.tendsto (A,B)).eventually h)
  exact ⟨U,hU,V,hV,fun M hm N hn => he (a:=(M,N)) ⟨hm,hn⟩⟩

/-- Each product may have its own fixed point on the conic. -/
theorem rotation_basis {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
    {v : ℂ → Vec 3} {x : ℂ} (hB : Polarized 0 a Q B) (hs : Shape a)
    (hv : AnalyticAt ℂ v x) (hn : v x ≠ 0) (hp : v x ∈ piece a B 1)
    (hm : ∀ c : ℂ, deriv v x ≠ c • v x) (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0)
    {U : Set ℂ} (hU : U ∈ 𝓝 x) {L : Set (Mat 3)} (hL : L ∈ 𝓝 (1:Mat 3)) :
    ∃ b : Fin 9 → RationalChange 3, ∃ W ∈ 𝓝 (1 : Mat 3),
      (∀ i, Isom Q (b i) ∧ (b i).l ∈ L) ∧
      Submodule.span ℂ (range (fun i => (b i).l)) = ⊤ ∧
      ∀ R, Isom Q R → R.l ∈ W → ∀ i j k,
        Fix v U (b i * R) ∧ Fix v U (b i * b j) ∧ Fix v U (b i * b j * b k) := by
  obtain ⟨t,hplus,hminus,hl,hf⟩ := Rotation.center hB hs hv hn hp hm he hU hL
  let X := generator a B t
  let A := cayley X
  let S := fixes Q v U
  have h₁ : S ∈ 𝓝 (A * 1) := by simpa only [mul_one,pow_one] using hf 1 (by decide) (by decide)
  have h₂ : S ∈ 𝓝 (A * A) := by simpa only [pow_two] using hf 2 (by decide) (by decide)
  have h₃ : S ∈ 𝓝 (A * A * A) := by simpa only [pow_succ,pow_zero,one_mul] using hf 3 (by decide) (by decide)
  obtain ⟨P,hP,W,hW,hPW⟩ := box_mul h₁
  obtain ⟨D,hD,E,hE,hDE⟩ := box_mul h₃
  obtain ⟨F,hF,G,hG,hFG⟩ := box_mul (inter_mem h₂ hD)
  let K := L ∩ P ∩ E ∩ F ∩ G
  have hK : K ∈ 𝓝 A := inter_mem (inter_mem (inter_mem (inter_mem hl hP) hE) hF) hG
  obtain ⟨H,hHK,hopen,hA⟩ := mem_nhds_iff.mp hK
  have hne : (patch Q H).Nonempty := near_cayley hB.nondegenerate hB.symmetric_three
    (generator_real hB t) (generator_skew hB t) hplus hminus (hopen.mem_nhds hA)
  obtain ⟨b,hb,hspan⟩ := basis_of_open hB.nondegenerate hB.symmetric_three hopen hne
  have hmem (i) : (b i).l ∈ K := hHK (hb i).2
  have hiso (i) : Isom Q (b i) := (hb i).1
  refine ⟨b,W,hW,fun i => ⟨hiso i,(hmem i).1.1.1.1⟩,hspan,?_⟩
  intro R hR hr i j k
  have hIJ := hFG _ (hmem i).1.2 _ (hmem j).2
  exact ⟨hPW _ (hmem i).1.1.1.2 _ hr _ ((hiso i).mul hR) rfl,
    hIJ.1 _ ((hiso i).mul (hiso j)) rfl,
    hDE _ hIJ.2 _ (hmem k).1.1.2 _ (((hiso i).mul (hiso j)).mul (hiso k)) rfl⟩

end
end ZilberPink.Fuchsian.SpinSquare
