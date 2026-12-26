import ZilberPink.Spectrum.Products.Interchange

/-!
# Product registers for presentations

Pair each variable of one system with every variable of the other.
The same rearrangement pairs the letters at each site.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {γ δ : Type}

abbrev paired (X : γ → Type) (Y : δ → Type) (a : γ × δ) := X a.1 × Y a.2

def pairIndex (μ : γ → Type) (ν : δ → Type) : Sigma (paired μ ν) ≃ Sigma μ × Sigma ν where
  toFun z := (⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩)
  invFun z := ⟨(z.1.1,z.2.1),(z.1.2,z.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def pairRegister (X μ : γ → Type) (Y ν : δ → Type) :
    Register (paired X Y) (paired μ ν) ≃ Register X μ × Register Y ν where
  toFun z := (⟨(pairIndex μ ν z.1).1,z.2.1⟩,⟨(pairIndex μ ν z.1).2,z.2.2⟩)
  invFun z := ⟨(pairIndex μ ν).symm (z.1.1,z.2.1),(z.1.2,z.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end
end ZilberPink.Spectrum.Presentation

/-!
## Copies of independent wire generators

A register word is a tuple of local letters. Inject each
alphabet into the ambient one and tag each letter by its copy.
The sum of the copies has exactly one wire block per copy,
even when some multiplicities are zero. See §§B4–B5 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
noncomputable section

def Complement.wireLabels {κ L : Type} {D E : κ → Type}
    (rows : (∀ j, D j) ≃ L) (letter : ∀ j, D j ↪ E j) : L ↪ ∀ j, E j where
  toFun x j := letter j (rows.symm x j)
  inj' _ _ h := rows.symm.injective (funext fun j => (letter j).injective (congrFun h j))

namespace Presentation.Data

structure Wires (P : Data) where
  D : P.γ → P.κ → Type
  [finiteD : ∀ t j, Fintype (D t j)]
  [inh : ∀ t j, Nonempty (D t j)]
  rows : ∀ t, (∀ j, D t j) ≃ P.X t
  letter : ∀ t j, D t j ↪ P.D t j
  generator : ∀ t, P.generator t = Complement.labels (Complement.wireLabels (rows t) (letter t))

attribute [instance] Wires.finiteD Wires.inh

namespace Wires
variable {P : Data} (w : Wires P)

abbrev u (t : P.γ) := Complement.wireLabels (w.rows t) (w.letter t)

variable (μ : P.γ → Type)

def code : Register P.X μ ↪ ∀ j, Alphabet P.D μ j where
  toFun x j := ⟨x.1,w.u x.1.1 x.2 j⟩
  inj' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he : a = b := congrArg Sigma.fst (congrFun h (Classical.arbitrary P.κ))
    subst b
    have hxy : x = y := (w.u a.1).injective (tagAt_injective (fun c : Sigma μ => P.D c.1) a h)
    rw [hxy]

def blocks [∀ t, Fintype (μ t)] : Complement.Blocks (w.code μ) where
  β := Sigma μ
  D a := w.D a.1
  rows := Equiv.sigmaCongrRight fun a : Sigma μ => w.rows a.1
  code a j x := ⟨a,w.letter a.1 j x⟩
  word a x := by
    change (fun j => (⟨a,w.letter a.1 j ((w.rows a.1).symm (w.rows a.1 x) j)⟩ : Alphabet P.D μ j)) = _
    rw [Equiv.symm_apply_apply]

theorem copies :
    Presentation.copies P.X P.D P.generator μ = Complement.labels (w.code μ) := by
  classical
  ext ⟨a,x⟩ y
  simp only [Presentation.copies, stackRows,w.generator,Complement.labels]
  rw [Finset.sum_eq_single (w.u a.1 x)]
  · have he : tagAt (fun b : Sigma μ => P.D b.1) a (w.u a.1 x) = w.code μ ⟨a,x⟩ := rfl
    rw [he]
    simp [u,eq_comm]
  · intro z _ hz
    exact ite_eq_right_iff.mpr (fun _ => if_neg hz)
  simp

end Wires
end Presentation.Data
end
end ZilberPink.Spectrum

/-!
## Wire catalogues on a fixed cloud

The local alphabets of independent wires embed into the ambient
alphabets. Pairing two catalogues and their copies pairs their
register words at every site. See §B5 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section

/-- A finite list of products of wires, independent of the evaluation. -/
structure WireCatalogue (κ : Type) where
  γ : Type
  [types : Fintype γ]
  X : γ → Type
  [finiteX : ∀ t, Fintype (X t)]
  D : γ → κ → Type
  [finiteD : ∀ t j, Fintype (D t j)]
  E : γ → κ → Type
  [finiteE : ∀ t j, Fintype (E t j)]
  [inh : ∀ t j, Nonempty (E t j)]
  rows : ∀ t, (∀ j, E t j) ≃ X t
  letter : ∀ t j, E t j ↪ D t j

attribute [instance] WireCatalogue.types WireCatalogue.finiteX WireCatalogue.finiteD WireCatalogue.finiteE WireCatalogue.inh

namespace WireCatalogue

abbrev mul {κ : Type} (B C : WireCatalogue κ) : WireCatalogue κ where
  γ := B.γ × C.γ
  X := paired B.X C.X
  D a j := B.D a.1 j × C.D a.2 j
  E a j := B.E a.1 j × C.E a.2 j
  rows a := (Equiv.arrowProdEquivProdArrow κ _ _).trans ((B.rows a.1).prodCongr (C.rows a.2))
  letter a j := (B.letter a.1 j).prodMap (C.letter a.2 j)

variable (P : Data) (B C : WireCatalogue P.κ)

abbrev data : Data :=
  { P with
    γ := B.γ
    types := B.types
    X := B.X
    finiteX := B.finiteX
    D := B.D
    finiteD := B.finiteD
    generator t := Complement.labels (Complement.wireLabels (B.rows t) (B.letter t))
    full _ := Complement.labels_full _ }

def wires : (B.data P).Wires where
  D := B.E
  rows := B.rows
  letter := B.letter
  generator _ := rfl

theorem mul_code (μ : B.γ → Type) (ν : C.γ → Type) :
    (Equiv.piCongrRight (fun j => pairRegister (fun t => B.D t j) μ (fun t => C.D t j) ν)) ∘
      ((B.mul C).wires P).code (paired μ ν) =
        Complement.productLabels ((B.wires P).code μ) ((C.wires P).code ν) ∘
          pairRegister B.X μ C.X ν := rfl

end WireCatalogue
end
end ZilberPink.Spectrum.Presentation
