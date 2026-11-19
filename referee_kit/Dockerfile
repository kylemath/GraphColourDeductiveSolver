FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    clang \
    curl \
    git \
    make \
    python3 \
    zsh \
    && rm -rf /var/lib/apt/lists/*

# Install elan pinned to the repository's lean-toolchain (leanprover/lean4:v4.35.0-rc3)
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \
    | sh -s -- -y --default-toolchain leanprover/lean4:v4.35.0-rc3
ENV PATH="/root/.elan/bin:${PATH}"

WORKDIR /workspace
COPY . /workspace

# Track A: Zero-dependency Python 3 audit of all 4 mathematical pillars (~8s)
RUN python3 referee_kit/verify_standalone.py

CMD ["zsh", "referee_kit/run_kernel_audit.sh"]
