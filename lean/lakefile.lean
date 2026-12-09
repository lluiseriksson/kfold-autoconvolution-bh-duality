import Lake
open Lake DSL

package autoconvolution_bh where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib AutoconvolutionBh where
  roots := #[`AutoconvolutionBh]
