#!/usr/bin/awk -f

function pair(src, dst) {
    N++
    SRC[N] = src
    DST[N] = dst
}

# replace every occurrence of src in s by rep
# (gsub seems to reinterpret backslashes in rep at substitution time)
function subst(s, src, rep, i, out) {
    out = ""
    while ((i = index(s, src)) > 0) {
        out = out substr(s, 1, i - 1) rep
        s = substr(s, i + length(src))
    }
    return out s
}

BEGIN {
    SEP      = ","

    # NOTE: any longer string must come BEFORE a shorter one occurring inside it
    # (e.g. ⊢ᵛ before ⊢)
    pair("⊢ᵛ", "$\\vdash^{\\textsf{v}}$")
    pair("⊢ᶜ", "$\\vdash^{\\textsf{c}}$")
    pair("⊢ᵖ", "$\\vdash^{\\textsf{p}}$")
    pair("⊢",  "$\\vdash$")

    # Greek letters
    pair("Γ", "$\\Gamma$")
    pair("γ", "$\\gamma$")
    pair("Δ", "$\\Delta$")
    pair("β", "$\\beta$")
    pair("δ", "$\\delta$")
    pair("φ", "$\\varphi$")
    pair("ψ", "$\\psi$")
    pair("Ψ", "$\\Psi$")
    pair("π", "$\\pi$")
    pair("ρ", "$\\rho$")
    pair("σ", "$\\sigma$")
    pair("ε", "$\\varepsilon$")
    pair("η", "$\\eta$")	
    pair("Σ", "$\\Sigma$")
    pair("θ", "$\\theta$")
    pair("τ", "$\\tau$")
    pair("λ", "$\\lambda$")
    pair("∀", "$\\forall$")

    # letter-like symbols
    pair("ℛ", "$\\mathcal{R}$")
    pair("𝒜", "$\\mathscr{A}$")
    pair("𝒟", "$\\mathscr{D}$")
    pair("𝒪", "$\\mathscr{O}$")
    pair("𝓅", "$\\wp$")
    pair("𝐖", "$\\mathbf{W}$")
    pair("𝐕", "$\\mathbf{V}$")
    pair("𝐊", "$\\mathbf{K}$")
    pair("ℕ", "$\\mathbb{N}$")
    pair("𝟙", "$\\mathbf{1}$")
    pair("ℓ", "$\\ell$")

    # relations and operators
    pair("∋", "$\\ni$")
    pair("∈", "$\\in$")
    pair("∙", "$\\cdot$")         # context extension Γ ∙ X
    pair("·", "$\\cdot$")         # environment extension γ · W
    pair("≡", "$\\equiv$")
    pair("≈", "$\\approx$")
    pair("∶", "$:$")
    pair("∷", "$::$")
    pair("⊇", "$\\supseteq$")
    pair("⊎", "$\\uplus$")
    pair("∘", "$\\circ$")
    pair("⊘", "$\\oslash$")
    pair("∣", "$\\mid$")
    pair("×", "$\\times$")
    pair("⇒", "$\\Rightarrow$")
    pair("⊤", "$\\top$")
    pair("⊥", "$\\bot$")

    # brackets and separators
    pair("⟨", "$\\langle$")
    pair("⟩", "$\\rangle$")
    pair("⟦", "$\\llbracket$")
    pair("⟧", "$\\rrbracket$")
    pair("﹝", "$[$")
    pair("﹞", "$]$")
    pair("╎", "$|$")
    pair("；", ";")
    pair("⋄", "$\\diamond$")
    pair("◻", "$\\square$")
    pair("◅", "$\\triangleleft$")
    pair("∎", "$\\blacksquare$")
    pair("′", "$'$")

    # superscript letters
    # must stay BELOW ⊢ᵛ/⊢ᶜ above
    pair("ᶜ", "$^{c}$")
    pair("ᵛ", "$^{v}$")
    pair("ᵏ", "$^{k}$")
    pair("ᴱ", "$^{E}$")
    pair("ᴷ", "$^{K}$")
    pair("ⱽ", "$^{V}$")
    pair("ᴳ", "$^{G}$")
    pair("ᴹ", "$^{M}$")
    pair("ᵐ", "$^{m}$")
    pair("ⁿ", "$^{n}$")	
    pair("ᵖ", "$^{p}$")
    pair("ˢ", "$^{s}$")
    pair("ʷ", "$^{w}$")
    pair("ˣ", "$^{x}$")
    pair("ꟲ", "$^{C}$")
    pair("ꟴ", "$^{Q}$")

    # subscripts
    pair("₀", "$_{0}$")
    pair("₁", "$_{1}$")
    pair("₂", "$_{2}$")
    pair("₃", "$_{3}$")
}

# tolerate CRLF line endings and trailing padding
{ sub(/\r$/, ""); sub(/[ \t]+$/, "") }

/^%<\*[^>]*>$/ { # opening marker %<*Tag>
    cur    = substr($0, 4, length($0) - 4)
    active = (TAG == "" || index(SEP TAG SEP, SEP cur SEP))
    if (active) print
    inside = 1
    next
}

/^%<\/[^>]*>$/ { # closing marker %</Tag>
    if (inside && active) print
    inside = 0
    next
}

inside && active {
    for (i = 1; i <= N; i++) $0 = subst($0, SRC[i], DST[i])
    print
}
